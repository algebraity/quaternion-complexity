import QuaternionComplexity.Imag.Dual

/-! A family of n terms leaves at least 9−n independent tests that
annihilate all its input products. Choose successive pivots as early as
possible, clearing every previous pivot. This gives a small exhaustive
list of upper bounds on the set of product labels. -/
namespace QuaternionComplexity.Imag
open Finset

def dropBits (A B : ℕ) := A ^^^ (A &&& B)

@[simp] theorem bit_drop {A B i} : Bit (dropBits A B) i ↔ Bit A i ∧ ¬Bit B i := by
  simp only [dropBits,Bit,Nat.testBit_xor,Nat.testBit_and]
  cases A.testBit i <;> cases B.testBit i <;> decide

def rows := List.range' 1 121
def clearPivots (J : List (Fin 5)) (r : ℕ) := J.all (skips r)

def vacant (r : ℕ) := (packedProbe (rowNo r)).nonzero

def chart : ℕ → ℕ → List (Fin 5) → ℕ → List ℕ
  | 0, _, _, M => [M]
  | k+1, lo, J, M =>
    rows.flatMap fun r =>
      if lo ≤ (pivot r).val ∧ (pivot r).val + k < 5 ∧ clearPivots J r = true then
        chart k ((pivot r).val+1) (pivot r::J) (dropBits M (vacant r))
      else []

def charts (n : ℕ) := chart (9-n) 0 [] (2^196-1)

namespace Reduced
variable {n : ℕ} {d : D n} (e : Reduced d)

def admissible (J : List (Fin 5)) (r : ℕ) :=
  r ∈ rows ∧ clearPivots J r = true ∧ ∀ i, e.value i (row r) = 0

theorem next_row (J : List (Fin 5)) (h : n + J.length < 9) :
    ∃ r, e.admissible J r := by
  let B : Fin n ⊕ Fin J.length → Probe := Sum.elim
    (fun i => outer (e.a i) (e.b i)) (fun j => axis (slot (J.get j)))
  obtain ⟨w,hw,he⟩ := exists_perp B (by simpa)
  have hz : ∀ i, e.value i w = 0 := fun i => he (.inl i)
  have hj (i) (hi : i ∈ J) : w (slot i) = 0 := by
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hi
    exact (axis_pairing w _).symm.trans (he (.inr j))
  obtain ⟨r,hr,eq⟩ := row_rep hw (e.vanish hz)
  refine ⟨r,hr,List.all_eq_true.mpr ?_,?_⟩
  · intro i hi
    apply (row_skip hr i).mpr
    have ht := hj i hi
    rcases eq with rfl|rfl
    · exact ht
    simpa using ht
  intro i
  rcases eq with rfl|rfl
  · exact hz i
  have hh := hz i
  rw [value,show ∀ u : Probe, pairing u (-row r) = -pairing u (row r)
    from fun u => (innerLin u).map_neg _,neg_eq_zero] at hh
  exact hh

def CoversPairs (M : ℕ) := ∀ i, Bit M (e.pair i)

theorem charts_aux (k lo : ℕ) (J : List (Fin 5)) (M : ℕ)
    (h : n + J.length + k ≤ 9) (low : lo ≤ 5)
    (early : ∀ r, e.admissible J r → lo ≤ (pivot r).val) (ok : e.CoversPairs M) :
    lo + k ≤ 5 ∧ ∃ R ∈ chart k lo J M, e.CoversPairs R := by
  classical
  induction k generalizing lo J M with
  | zero => exact ⟨low,M,by simp [chart],ok⟩
  | succ k ih =>
    have ex := e.next_row J (by omega)
    have exists_pivot : ∃ t : ℕ, ∃ r, e.admissible J r ∧ (pivot r).val = t := by
      obtain ⟨r,hr⟩ := ex
      exact ⟨_,r,hr,rfl⟩
    obtain ⟨r,hr,eq⟩ := Nat.find_spec exists_pivot
    have lb := early r hr
    have lower (s) (hs : e.admissible (pivot r :: J) s) : (pivot r).val+1 ≤ (pivot s).val := by
      have sub := List.all_eq_true.mp hs.2.1
      have adm : e.admissible J s :=
        ⟨hs.1,List.all_eq_true.mpr (fun i hi => sub i (List.mem_cons_of_mem _ hi)),hs.2.2⟩
      have b := Nat.find_min' exists_pivot (show ∃ u, e.admissible J u ∧
        (pivot u).val = (pivot s).val from ⟨s,adm,rfl⟩)
      have ne : (pivot s).val ≠ (pivot r).val := by
        intro e
        apply row_pivot hs.1
        rw [Fin.ext e]
        exact (row_skip hs.1 _).mp (sub _ (List.mem_cons_self ..))
      omega
    have valid : e.CoversPairs (dropBits M (vacant r)) := by
      intro t
      refine bit_drop.mpr ⟨ok t,?_⟩
      rw [vacant,(packed_exact _).trial e t,row_no hr.1]
      exact not_not.mpr (hr.2.2 t)
    obtain ⟨size,R,hR,hv⟩ := ih _ _ _ (by simp;omega) (by omega) lower valid
    refine ⟨by omega,R,?_,hv⟩
    rw [chart,List.mem_flatMap]
    refine ⟨r,hr.1,?_⟩
    rw [ite_eq_left (show lo ≤ (pivot r).val ∧ (pivot r).val + k < 5 ∧ clearPivots J r = true from ⟨lb,by omega,hr.2.1⟩)]
    exact hR

theorem chart_cover (hn : n ≤ 9) : ∃ R ∈ charts n, e.CoversPairs R :=
  (e.charts_aux (9-n) 0 [] _ (by simp;omega) (by decide) (fun _ _ => Nat.zero_le _)
    (fun i => bit_range.mpr (e.pair_lt i))).2

end Reduced
end QuaternionComplexity.Imag
