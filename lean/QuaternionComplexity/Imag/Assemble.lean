import QuaternionComplexity.Imag.Units

/-! Assemble arbitrary tests from the nine unit tests. Row tables need
only 27 entries. A test label always decodes to an actual test matrix. -/
namespace QuaternionComplexity.Imag
open Finset

namespace Trit

def load4 (v : ℕ) : ℕ :=
  (if v.testBit 196 then 1 else 0) + (if v.testBit 197 then 3 else 0) +
  (if v.testBit 198 then 9 else 0) + (if v.testBit 199 then 27 else 0)

def diff (a b : ℕ) := a-b+(b-a)
def result (X : Trit) := diff (load4 X.pos) (load4 X.neg)

theorem Exact.result {X : Trit} {p} (h : X.Exact p) : X.result = label (target p) := by
  have k (v : W) :
      diff ((if v 0 = 1 then 1 else 0) + (if v 1 = 1 then 3 else 0) +
        (if v 2 = 1 then 9 else 0) + (if v 3 = 1 then 27 else 0))
        ((if v 0 = -1 then 1 else 0) + (if v 1 = -1 then 3 else 0) +
        (if v 2 = -1 then 9 else 0) + (if v 3 = -1 then 27 else 0)) = label v := by
    revert v; decide +kernel
  have e (i : Fin 4) : X.pos.testBit (196+i.val) = decide (target p i = 1) ∧
      X.neg.testBit (196+i.val) = decide (target p i = -1) := h.2 i
  have a := e 0
  have b := e 1
  have c := e 2
  have d := e 3
  norm_num at a b c d
  simp only [Trit.result,load4,a.1,b.1,c.1,d.1,a.2,b.2,c.2,d.2,decide_eq_true_eq]
  exact k _

end Trit

def basisEntry (i : Fin 9) (a : ℕ) : Probe :=
  if a = 0 then -axis i else if a = 1 then 0 else axis i

def basisMask (i : Fin 9) (a : ℕ) : Trit :=
  if a = 0 then (unitMask i.val).opp else if a = 1 then Trit.empty else unitMask i.val

theorem basis_exact (i : Fin 9) (a : ℕ) : (basisMask i a).Exact (basisEntry i a) := by
  unfold basisMask basisEntry
  split
  · exact (unitMask_exact i).opp
  split
  · exact Trit.exact_empty
  exact unitMask_exact i

def trio (i j k : Fin 9) (z : ℕ) : Probe :=
  basisEntry i (z%3) + basisEntry j (z/3%3) + basisEntry k (z/9%3)

def trioMask (i j k : Fin 9) (z : ℕ) : Trit :=
  ((basisMask i (z%3)).plus (basisMask j (z/3%3))).plus (basisMask k (z/9%3))

theorem trio_exact (i j k : Fin 9) (z : ℕ) : (trioMask i j k z).Exact (trio i j k z) :=
  ((basis_exact i _).add (basis_exact j _)).add (basis_exact k _)

def decode (z : ℕ) : Probe :=
  trio 0 1 2 (z%27) + trio 3 4 5 (z/27%27) + trio 6 7 8 (z/729%27)

def packedProbe (z : ℕ) : Trit :=
  ((trioMask 0 1 2 (z%27)).plus (trioMask 3 4 5 (z/27%27))).plus (trioMask 6 7 8 (z/729%27))

theorem packed_exact (z : ℕ) : (packedProbe z).Exact (decode z) :=
  ((trio_exact 0 1 2 _).add (trio_exact 3 4 5 _)).add (trio_exact 6 7 8 _)

theorem test_hit {n} {d : D n} (e : Reduced d) {z : ℕ} (nz : (packedProbe z).result ≠ 0) :
    ∃ i, Bit (packedProbe z).nonzero (e.pair i) := by
  rw [(packed_exact _).result,Ne,zero_label (.inr rfl)] at nz
  obtain ⟨i,hi⟩ := e.hit nz
  exact ⟨i,((packed_exact _).trial e i).mpr hi⟩

theorem test_single {n} {d : D n} (e : Reduced d) {z : ℕ} (nz : (packedProbe z).result ≠ 0)
    {i} (hi : ∀ j, Bit (packedProbe z).nonzero (e.pair j) → j = i) :
    (packedProbe z).result = label (e.c i) := by
  rw [(packed_exact _).result,Ne,zero_label (.inr rfl)] at nz
  rw [(packed_exact _).result]
  exact e.column nz (fun j hj => hi j (((packed_exact _).trial e j).mpr hj))

end QuaternionComplexity.Imag
