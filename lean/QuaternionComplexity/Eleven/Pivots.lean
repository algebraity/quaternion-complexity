import QuaternionComplexity.Eleven.Sides

/-! Each of the six-term sets uses six distinct labels of the other
stage. Its centre therefore has a singleton label, and at most two of
the six labels can be singletons. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset

variable {n : ℕ} {d : Decomp n} {a b : Fin n → V}

def Compatible (A : Sides a) (B : Sides b) :=
  ∀ k, Set.InjOn B.tag ↑(A.side k)

theorem Frame.diff (B : Frame a) {i j} (hit : a j ≠ 0) (h : ∀ c : ℚ, a i ≠ c • a j) :
    B.tag i ≠ B.tag j := by
  intro he
  have hn : B.amp j ≠ 0 := fun h => hit (by rw [B.eqn j,h,zero_smul])
  apply h (B.amp i * (B.amp j)⁻¹)
  rw [B.eqn i,B.eqn j,he,mul_smul,inv_smul_smul₀ hn]

theorem Sides.compatible (A : Sides d.a) (B : Sides d.b) (C : Sides d.c) :
    Compatible A B ∧ Compatible A C := by
  constructor
  · intro k i hi j hj he
    by_contra ne
    obtain ⟨_,_,h,hi,hj⟩ := A.coactive hi hj
    exact B.diff (h.active hj).2.1 (h.indep hj hi (Ne.symm ne)).1 he
  intro k i hi j hj he
  by_contra ne
  obtain ⟨_,_,h,hi,hj⟩ := A.coactive hi hj
  exact C.diff (h.active hj).2.2 (h.indep hj hi (Ne.symm ne)).2 he

namespace Compatible

variable {A : Sides a} {B : Sides b} (h : Compatible A B)

include h in
theorem center_single : A.center ∈ B.atTags singles := by
  have he : B.atTags {B.tag A.center} = {A.center} := by
    ext i
    rw [B.mem_tags,mem_singleton,mem_singleton]
    constructor
    · intro e
      obtain ⟨k,hk⟩ := A.on_side i
      exact h k hk (A.center_mem k) e
    rintro rfl
    rfl
  have hc := congrArg Finset.card he
  rw [B.count,sum_singleton,B.freq_eq,card_singleton] at hc
  rw [B.mem_tags]
  generalize B.tag A.center = l at *
  fin_cases l <;> first | decide | norm_num at hc

include h in
theorem no_three {k} {T : Finset (Fin n)} (ht : T ⊆ A.side k) (hc : 3 ≤ T.card)
    (hs : T ⊆ B.atTags singles) : False := by
  have card : (B.atTags singles).card = 3 := by
    rw [B.count]
    norm_num [singles,B.freq_eq]
  have eq := eq_of_subset_of_card_le hs (card.le.trans hc)
  let U := (A.side (!k)).erase A.center
  have cover : Set.MapsTo B.tag ↑U ↑leaves := by
    intro i hi
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    have hn : B.tag i ∉ singles := by
      intro h
      have hm := B.mem_tags.mpr h
      rw [← eq] at hm
      exact hne (A.both (ht hm) hi)
    exact (show ∀ l, l ∉ singles → l ∈ leaves by decide) _ hn
  have bound := card_le_card_of_injOn _ cover
    (show Set.InjOn B.tag ↑U from fun i hi j hj => h _ (mem_of_mem_erase hi) (mem_of_mem_erase hj))
  rw [show U = (A.side (!k)).erase A.center from rfl,card_erase_of_mem (A.center_mem _),
    A.size,show leaves.card = 4 from by decide] at bound
  omega

end Compatible
end QuaternionComplexity.H
