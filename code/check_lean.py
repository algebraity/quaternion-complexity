#!/usr/bin/env python3
"""Build the Lean library with Lake, audit its axioms, and optionally replay it in a fresh kernel.

The audit in lean/Audit.lean checks the axioms of every declaration in every library module
and prints a report for each principal theorem. This script requires that the library imports
every module under lean/QuaternionComplexity, that the audit covered all of them, and that every
report lists only propext, Classical.choice, and Quot.sound. With --replay it also runs Lean's
leanchecker on the compiled library, starting from an empty environment.

    python3 code/check_lean.py --jobs 1 --memory 14
    python3 code/check_lean.py --jobs 1 --memory 14 --replay
"""

import argparse
import os
import re
import resource
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
LIBRARY = "QuaternionComplexity"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(r"^import\s+(" + LIBRARY + r"[.\w]*)\s*$", re.M)


def imported_modules():
    """Every library module reachable from the umbrella module."""
    seen, stack = set(), [LIBRARY]
    while stack:
        name = stack.pop()
        if name in seen:
            continue
        seen.add(name)
        stack.extend(IMPORT.findall((LEAN / (name.replace(".", "/") + ".lean")).read_text(encoding="utf-8")))
    return seen


def library_modules():
    files = sorted((LEAN / LIBRARY).rglob("*.lean"))
    return {LIBRARY} | {LIBRARY + "." + ".".join(p.relative_to(LEAN / LIBRARY).with_suffix("").parts) for p in files}


def run(command, jobs, memory, deep=False, **kwargs):
    env = dict(os.environ)
    if jobs:
        env["LEAN_NUM_THREADS"] = str(jobs)

    def limit():
        if deep:
            # the kernel replay recurses deeply on the large certificate proofs
            soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
            stack = 64 * 1024**2
            if soft != resource.RLIM_INFINITY and (hard == resource.RLIM_INFINITY or hard >= stack) and soft < stack:
                resource.setrlimit(resource.RLIMIT_STACK, (stack, hard))
        if memory:
            size = int(memory * 1024**3)
            resource.setrlimit(resource.RLIMIT_AS, (size, size))

    return subprocess.run(command, cwd=ROOT, env=env, preexec_fn=limit, **kwargs)


def audit(log, expected):
    report = re.search(r"Verified axiom dependencies of (\d+) declarations \((\d+) theorems\) "
                       r"in (\d+) library modules\.", log)
    if not report or int(report[3]) != expected:
        raise ValueError(f"The audit did not cover all {expected} library modules")
    print(report[0])
    names = re.findall(r"^#print axioms (\S+)", (LEAN / "Audit.lean").read_text(encoding="utf-8"), re.M)
    if len(names) != len(set(names)):
        raise ValueError("Audit.lean reports a declaration twice")
    for name in names:
        found = re.search("'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", log)
        if found:
            extra = {a.strip() for a in found[1].split(",")} - STANDARD
            if extra:
                raise ValueError(f"{name} depends on {', '.join(sorted(extra))}")
        elif f"'{name}' does not depend on any axioms" not in log:
            raise ValueError(f"No audit report for {name}")
    print(f"All {len(names)} named reports list only standard axioms.")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--jobs", type=int, help="Lean worker threads, set through LEAN_NUM_THREADS")
    parser.add_argument("--memory", type=float, metavar="GIB", help="address-space limit for Lake and each Lean process")
    parser.add_argument("--replay", action="store_true", help="also replay the library with leanchecker --fresh")
    args = parser.parse_args()
    try:
        missing = library_modules() - imported_modules()
        if missing:
            raise ValueError(f"{LIBRARY}.lean does not import {', '.join(sorted(missing))}")
        run(["lake", "build", LIBRARY], args.jobs, args.memory, check=True)
        threads = [f"-j{args.jobs}"] if args.jobs else []
        result = run(["lake", "env", "lean", *threads, "-DwarningAsError=true", "-DElab.async=false", "-s", "65536",
                      str(LEAN / "Audit.lean")], args.jobs, args.memory, capture_output=True, text=True)
        log = result.stdout + result.stderr
        (ROOT / ".lake" / "audit.log").write_text(log, encoding="utf-8")
        if result.returncode:
            print(log)
            raise ValueError("lean/Audit.lean failed")
        audit(log, len(library_modules()))
        if args.replay:
            run(["lake", "env", "leanchecker", "--fresh", LIBRARY], args.jobs, args.memory, deep=True, check=True)
            print(f"leanchecker replayed {LIBRARY} and its imports in a fresh environment.")
    except (ValueError, subprocess.CalledProcessError) as error:
        print(f"check_lean: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
