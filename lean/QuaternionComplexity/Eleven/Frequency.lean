import QuaternionComplexity.Eleven.Labels

/-! Occurrence constraints for the seven directions of a chain. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset

variable {n : ℕ} {d : Decomp n}

structure Counts (w : Label → ℕ) : Prop where
  total : w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + w 6))))) = 11
  left : 4 ≤ w 0 + w 1
  right : 4 ≤ w 2 + w 3
  lsum : w 0 + (w 1 + w 4) ≤ 5
  rsum : w 2 + (w 3 + w 5) ≤ 5
  out₀ : 4 ≤ w 0 + (w 4 + w 6)
  out₁ : 4 ≤ w 1 + (w 4 + w 6)
  out₂ : 4 ≤ w 2 + (w 5 + w 6)
  out₃ : 4 ≤ w 3 + (w 5 + w 6)
  pair₀ : w 0 + w 6 ≤ 5
  pair₁ : w 1 + w 6 ≤ 5
  pair₂ : w 2 + w 6 ≤ 5
  pair₃ : w 3 + w 6 ≤ 5

namespace Frame

variable (A : Frame d.a)

theorem cap {m} (U : Fin m → V) (L : Finset Label)
    (h : ∀ l ∈ L, Inside U (row A.f l)) : (∑ i ∈ L, A.freq i) + required m ≤ n := by
  rw [← A.count]
  apply left_cap d U
  intro i hi
  rw [A.eqn i]
  exact (h _ (A.mem_tags.mp hi)).scale _

theorem pair_cap (hn : n = 11) (i : Label) (hi : i ≠ 6) : A.freq i + A.freq 6 ≤ 5 := by
  have h := A.cap ![row A.f i,row A.f 6] {i,6} (by
    simp
    exact ⟨Inside.elem _ 0,Inside.elem _ 1⟩)
  simp only [sum_insert (show i ∉ ({6} : Finset Label) by simp [hi]),sum_singleton] at h
  change A.freq i + A.freq 6 + 6 ≤ n at h
  omega

theorem lower (L : Finset Label) (x : V) (hx : x ≠ 0)
    (h : ∀ l : Label, l ∉ L → values x l = 0) : 4 ≤ ∑ l ∈ L, A.freq l := by
  obtain ⟨y,hy⟩ := A.bijective.2 x
  have hny : y ≠ 0 := by rintro rfl; exact hx (hy.symm.trans (map_zero _))
  have hc := slice_cap d y hny (univ \ A.atTags L) (by
    intro i hi
    rw [A.eval,hy,h _ (by simpa using (mem_sdiff.mp hi).2),mul_zero])
  rw [← A.count]
  have e := card_sdiff_add_card_eq_card (subset_univ (A.atTags L))
  rw [card_univ,Fintype.card_fin] at e
  omega

theorem counts (hn : n = 11) : Counts A.freq := by
  refine ⟨A.total.symm.trans hn,?_,?_,?_,?_,?_,?_,?_,?_,A.pair_cap hn _ (by decide),
    A.pair_cap hn _ (by decide),A.pair_cap hn _ (by decide),A.pair_cap hn _ (by decide)⟩
  · simpa using A.lower {0,1} ![1,-1,0,0] (by intro h; have := congrFun h 0; simp at this)
      (by intro l; fin_cases l <;> norm_num [values])
  · simpa using A.lower {2,3} ![0,0,1,-1] (by intro h; have := congrFun h 2; simp at this)
      (by intro l; fin_cases l <;> norm_num [values])
  · have e := A.cap ![A.f 0,A.f 1] {0,1,4} (by
      simp
      exact ⟨Inside.elem _ 0,Inside.elem _ 1,(Inside.elem _ 0).add (Inside.elem _ 1)⟩)
    simp [required,hn] at e
    omega
  · have e := A.cap ![A.f 2,A.f 3] {2,3,5} (by
      simp
      exact ⟨Inside.elem _ 0,Inside.elem _ 1,(Inside.elem _ 0).add (Inside.elem _ 1)⟩)
    simp [required,hn] at e
    omega
  · simpa using A.lower {0,4,6} (axis 0) (by intro h; have := congrFun h 0; simp [axis] at this)
      (by intro l; fin_cases l <;> norm_num [values,axis])
  · simpa using A.lower {1,4,6} (axis 1) (by intro h; have := congrFun h 1; simp [axis] at this)
      (by intro l; fin_cases l <;> norm_num [values,axis])
  · simpa using A.lower {2,5,6} (axis 2) (by intro h; have := congrFun h 2; simp [axis] at this)
      (by intro l; fin_cases l <;> norm_num [values,axis])
  · simpa using A.lower {3,5,6} (axis 3) (by intro h; have := congrFun h 3; simp [axis] at this)
      (by intro l; fin_cases l <;> norm_num [values,axis])

end Frame
end QuaternionComplexity.H
