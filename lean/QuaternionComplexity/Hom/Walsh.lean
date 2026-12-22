import QuaternionComplexity.Hom.Lines

/-! Three mutually orthogonal full-support sign vectors in four
dimensions cannot all be produced with five dyadic gates. The list
includes all row and column sign choices up to projective labels. -/
namespace QuaternionComplexity.Hom
open Imag Finset

def triples : List (List ℕ) := [[14,22,34],[14,22,38],[14,34,38],[16,20,32],
  [16,20,40],[16,32,40],[20,32,40],[22,34,38]]

def reject (x y t : ℕ) (D : List ℕ) :=
  if t ∈ D then C44.meet (x :: y :: D.filter (· != t)) == 0 else true

theorem missing : ∀ D ∈ triples, C44.meet D = 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem excluded : ∀ x y : Fin 41, ∀ b : Bool,
    ∀ D ∈ triples, reject x.val y.val (join4 x y b) D = true := by decide +kernel

theorem join_sign (x y : W) :
    ∃ b, label (x+y) = join4 (label x) (label y) b := by
  obtain ⟨hx,ex⟩ := canonical (.inr rfl) x
  obtain ⟨hy,ey⟩ := canonical (.inr rfl) y
  have f := exact4 _ _ hx hy
  rcases ex with e|e <;> rcases ey with a|a
  · refine ⟨true,?_⟩
    rw [f]
    exact congrArg label (congrArg₂ (· + ·) e a)
  · refine ⟨false,?_⟩
    rw [f]
    exact congrArg label (congrArg₂ (· + ·) e a)
  · refine ⟨false,?_⟩
    rw [f,← neg_label (.inr rfl),neg_add]
    exact congrArg label (congrArg₂ (· + ·) (neg_eq_iff_eq_neg.mpr e) (congrArg Neg.neg a))
  refine ⟨true,?_⟩
  rw [f,← neg_label (.inr rfl),neg_add]
  exact congrArg label (congrArg₂ (· + ·) (neg_eq_iff_eq_neg.mpr e) (neg_eq_iff_eq_neg.mpr a))

variable {A : Finset ℕ} {D : List ℕ}

theorem Built.no_triple (h : Built A) (hc : A.card ≤ 10) (hd : D ∈ triples)
    (hall : ∀ i ∈ D, i ∈ A) : False := by
  have small {S : Finset ℕ} (b : Built S) (k : S.card ≤ 9) (a : ∀ i ∈ D, i ∈ S) : False := by
    obtain ⟨j,hj,r⟩ := b.cover covers44 (by decide +kernel) k
    exact (Bit.ne (Catalog.meet_bit.mpr ⟨hj,fun i hi => r i (a i hi)⟩)) (missing D hd)
  cases h with
  | base => exact small .base (by decide) hall
  | @add S x y h hx hy fresh =>
    rw [card_insert_of_notMem fresh] at hc
    by_cases hit : label (x+y) ∈ D
    · obtain ⟨j,hj,r⟩ := h.cover covers44 (by decide +kernel) (by omega)
      obtain ⟨b,he⟩ := join_sign x y
      have e := excluded ⟨_,Nat.lt_succ_of_le (h.bounded _ hx)⟩
        ⟨_,Nat.lt_succ_of_le (h.bounded _ hy)⟩ b D hd
      simp only [← he,reject,hit,↓reduceIte,beq_iff_eq] at e
      apply Bit.ne (i := j) _ e
      rw [Catalog.meet_bit,List.forall_mem_cons,List.forall_mem_cons]
      refine ⟨hj,r _ hx,r _ hy,?_⟩
      intro i hi
      obtain ⟨hi,ne⟩ := List.mem_filter.mp hi
      exact r _ ((mem_insert.mp (hall i hi)).resolve_left (by simpa using ne))
    apply small h (by omega)
    intro i hi
    exact (mem_insert.mp (hall _ hi)).resolve_left (by rintro rfl;contradiction)

end QuaternionComplexity.Hom
