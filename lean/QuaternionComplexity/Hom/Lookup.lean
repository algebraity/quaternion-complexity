import QuaternionComplexity.Hom.Dictionary
import QuaternionComplexity.Hom.Small

/-! Check the dictionary on both signs of every allowable operand.
Given the first operand, subtraction determines the second. Thus
we can also verify every possible way to form a diagonal entry
by one gate without assuming any completeness of the generator. -/
namespace QuaternionComplexity.Hom
open Imag Finset

def entry (q : Q) :=
  let v (j) := (q j + 1).val
  let n := v 0 + 3*(v 1 + 3*(v 2 + 3*(v 3 + 3*(v 4 +
    3*(v 5 + 3*(v 6 + 3*(v 7 + 3*(v 8 + 3*v 9))))))))
  n - 29524 + (29524 - n)

def lookup (q : Q) : ℕ :=
  let k := entry q
  (dictionary (k / 243) >>> (44 * (k % 243))) % 2^44

def sourceMask (i j : ℕ) : ℕ :=
  if i = 0 ∨ j = 0 then 1 else 1 ||| 2^i ||| 2^j

def goalMask (k : Fin 9) : ℕ :=
  if k.val % 4 = 0 then 1 ||| 2^(41 + k.val / 4) else 1

def allowed (d : Fin 3) (a b : ℕ) :=
  b == 0 || (a ||| b).testBit (41+d.val) || (recipes d).contains (a ||| b)

def checked (q : Q) (m : ℕ) :=
  (lookup q == m) && (lookup (-q) == m) &&
    (List.range 3).all fun i =>
      let d := Fin.ofNat 3 i
      allowed d m (lookup (target (corner d) - q)) &&
      allowed d m (lookup (target (corner d) - -q))

set_option maxHeartbeats 9000000 in
theorem check_goals : ∀ i, checked (target i) (goalMask i) = true := by decide +kernel

def checkRow (i : ℕ) := ∀ j : Fin 41, pairing (pt 4 i) (pt 4 j) = 0 →
  checked (outer (pt 4 i) (pt 4 j)) (sourceMask i j) = true

instance (i : ℕ) : Decidable (checkRow i) := by unfold checkRow;infer_instance

set_option maxHeartbeats 6000000 in
theorem check_products (i : Fin 41) : checkRow i.val := by
  fin_cases i <;> decide +kernel

end QuaternionComplexity.Hom
