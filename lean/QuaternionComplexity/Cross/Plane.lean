import QuaternionComplexity.Count

/-! Restrict the first argument to a plane. The slice map in the
second argument is injective. If only three terms remain, each vector
dual to one of their right factors must itself lie in the plane. -/
namespace QuaternionComplexity

namespace Cross
open Finset

variable {n : ℕ} {F : Type*} [Field F]

theorem cycle (x y z : Vec 3 F) : pairing (cross x y) z = pairing (cross y z) x := by
  simp [cross,pairing,Fin.sum_univ_succ]
  ring

theorem minor (x y : Vec 3 F) (h : cross x y = 0) (i j : Fin 3) :
    x i * y j = x j * y i := by
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  have h₂ := congrFun h 2
  simp [cross,sub_eq_zero] at h₀ h₁ h₂
  fin_cases i <;> fin_cases j <;> first | rfl | exact h₀ | exact h₁ | exact h₂ | exact h₀.symm | exact h₁.symm | exact h₂.symm

theorem perp₂ (u v : Vec 3 F) :
    ∃ x : Vec 3 F, x ≠ 0 ∧ pairing u x = 0 ∧ pairing v x = 0 := by
  obtain ⟨x,hx,h⟩ := exists_perp ![u,v] (by simp)
  exact ⟨x,hx,h 0,h 1⟩

theorem ker (u y : Vec 3 F) (h : ∀ x, pairing u x = 0 → cross x y = 0) : y = 0 := by
  funext j
  obtain ⟨x,hx,hu,hj⟩ := perp₂ u (axis j)
  rw [axis_pairing] at hj
  by_contra hn
  apply hx
  funext i
  apply (mul_eq_zero.mp ((minor x y (h x hu) i j).trans (by rw [hj,zero_mul]))).resolve_right hn

theorem single (u v y : Vec 3 F)
    (h : ∀ x, pairing u x = 0 → pairing v x = 0 → cross x y = 0) : pairing u y = 0 := by
  obtain ⟨x,hx,hu,hv⟩ := perp₂ u v
  by_contra hn
  apply hx
  funext i
  have he : x i * pairing u y = y i * pairing u x := by
    unfold pairing
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_left_comm,mul_left_comm (y i)]
    rw [minor x y (h x hu hv) i j,mul_comm (x j)]
  rw [hu,mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_right hn

abbrev Directions (F : Type*) [Field F] (n : ℕ) := Formula (cross (F := F)) n

theorem plane (d : Directions F n) (u : Vec 3 F) (hu : u ≠ 0) (T : Finset (Fin n))
    (hT : ∀ t ∈ T, ∀ x, pairing u x = 0 → pairing (d.a t) x = 0) :
    T.card + 4 ≤ n := by
  let R := univ \ T
  have h : 3 < Fintype.card R := by
    apply excess_of_single (fun t : R => d.b t.val) u _ _ hu
    · intro y hy
      apply ker u y
      intro x hx
      apply d.vanish
      intro t
      by_cases ht : t ∈ T
      · exact .inl (hT t ht x hx)
      exact .inr (hy ⟨t,mem_sdiff.mpr ⟨mem_univ _,ht⟩⟩)
    · intro i y hy
      apply single u (d.a i.val) y
      intro x hx hi
      apply d.vanish
      intro t
      by_cases ht : t ∈ T
      · exact .inl (hT t ht x hx)
      by_cases he : t = i.val
      · exact .inl (he.symm ▸ hi)
      exact .inr (hy ⟨t,mem_sdiff.mpr ⟨mem_univ _,ht⟩⟩ (fun hh => he (congrArg Subtype.val hh)))
  simp [R] at h
  omega

theorem ray (d : Directions F n) (v : Vec 3 F) (T : Finset (Fin n))
    (hT : ∀ t ∈ T, ∃ c : F, d.a t = c • v) : T.card + 4 ≤ n := by
  by_cases hv : v = 0
  · refine plane d (axis 0) (fun h => ?_) T ?_
    · have := congrFun h 0
      simp [axis] at this
    intro t ht x _
    obtain ⟨c,hc⟩ := hT t ht
    simp [hc,hv]
  apply plane d v hv T
  intro t ht x hx
  obtain ⟨c,hc⟩ := hT t ht
  simp [hc,hx]

theorem rank (d : Directions F n) : 5 ≤ n := by
  have hn := ray d 0 ∅ (by simp)
  simp at hn
  let i : Fin n := ⟨0,by omega⟩
  have := ray d (d.a i) {i} (by simp; exact ⟨1,by simp⟩)
  simpa using this

theorem unique (d : Directions F n) (hn : n ≤ 5) : Separate d.a := by
  intro i j c he
  by_contra hne
  have := ray d (d.a j) {i,j} (by
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact ⟨c,he⟩
    rw [mem_singleton.mp ht]
    exact ⟨1,by simp⟩)
  rw [card_pair hne] at this
  omega

end Cross
end QuaternionComplexity
