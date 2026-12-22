import QuaternionComplexity.Rot.Walsh
import Mathlib.Tactic.Abel

/-! With just one additional direction, that direction must occur in
the first gate producing each diagonal. In the Hadamard basis this
imposes three pairs of prescribed coordinate ratios. -/
namespace QuaternionComplexity.Rot

variable {i j k l : Fin 4} {x y D : V} {a b : ℚ} {A : Fin 4 → Prop}

def Need (A : Fin 4 → Prop) (D : V) (i : Fin 4) :=
  ∃ c : ℚ, c ≠ 0 ∧ ∃ u, Old A i u ∧ D = c • χ i + u

def Demand (A : Fin 4 → Prop) (D : V) := ∀ i, i ≠ 0 → Need A D i

theorem use_extra (h : Present (χ i) (x+y)) (hx : Old A i x)
    (hy : Line D y) : Need A D i := by
  obtain ⟨b,rfl⟩ := hy
  have hb : b ≠ 0 := by
    intro he
    rw [he,zero_smul,add_zero] at h
    exact hx.no_one h
  obtain ⟨a,ha,e⟩ := h
  refine ⟨b⁻¹*a,mul_ne_zero (inv_ne_zero hb) ha,_,hx.scale (-b⁻¹),?_⟩
  rw [mul_smul,← e,smul_add,inv_smul_smul₀ hb,neg_smul]
  abel

theorem necessary (hi : i ≠ 0) (h : Present (χ i) (x+y))
    (hx : Old A i x ∨ Line D x) (hy : Old A i y ∨ Line D y) : Need A D i := by
  rcases hx with hx|⟨a,rfl⟩ <;> rcases hy with hy|⟨b,rfl⟩
  · exact (hx.no_add hy h).elim
  · exact use_extra h hx ⟨_,rfl⟩
  · rw [add_comm] at h
    exact use_extra h hy ⟨_,rfl⟩
  rw [← add_smul] at h
  exact use_extra (by rw [zero_add];exact h) (Old.zero hi A) ⟨a+b,rfl⟩

theorem Need.eq (n : Need A D i) :
    (coeff D i ≠ 0 ∧ ∃ j, j ≠ i ∧ ∀ k, k ≠ i → k ≠ j → coeff D k = 0) ∨
    (∃ l, A l ∧ ∃ b : ℚ, coeff D i ≠ b * χ i l ∧ ∀ k, k ≠ i → coeff D k = b * χ k l) := by
  obtain ⟨a,ha,u,ho,rfl⟩ := n
  rcases ho with ⟨j,hj,b,rfl⟩|⟨l,hl,b,rfl⟩
  · left
    refine ⟨?_,j,hj,?_⟩
    · simp [coeff_mix,coeff_χ,axis,hj,ha]
    intro k ki kj
    simp [coeff_mix,coeff_χ,axis,ki.symm,kj.symm]
  right
  refine ⟨l,hl,b,?_,?_⟩
  · simp [coeff_mix,coeff_χ,coeff_axis,axis,ha]
  intro k ki
  simp [coeff_mix,coeff_χ,coeff_axis,axis,ki.symm]

theorem Demand.nonzero (h : Demand A D) : coeff D 0 ≠ 0 := by
  intro h₀
  have nz (i) (hi : i ≠ 0) : coeff D i ≠ 0 := by
    rcases (h _ hi).eq with c|⟨l,_,b,ne,he⟩
    · exact c.1
    have hb : b = 0 := by simpa [χ_zero] using (he 0 hi.symm).symm.trans h₀
    simpa [hb] using ne
  rcases (h 1 (by decide)).eq with ⟨_,j,_,e⟩|⟨l,_,b,_,he⟩
  · obtain ⟨k,k₀,k₁,kj⟩ := skipThree 0 1 j
    exact nz k k₀ (e k k₁ kj)
  have hb : b = 0 := by simpa [χ_zero] using (he 0 (by decide)).symm.trans h₀
  exact nz 2 (by decide) (by simpa [hb] using he 2 (by decide))

theorem Demand.axis (h : Demand A D) (hi : i ≠ 0) :
    ∃ l, A l ∧ coeff D i ≠ coeff D 0 * χ i l ∧
      ∀ k, k ≠ i → coeff D k = coeff D 0 * χ k l := by
  rcases (h _ hi).eq with ⟨_,j,_,e⟩|⟨l,hl,b,ne,he⟩
  · have hj : j = 0 := by
      by_contra hj
      exact h.nonzero (e 0 hi.symm (Ne.symm hj))
    subst j
    obtain ⟨k,ki,k₀⟩ := skipTwo i 0
    obtain ⟨m,mi,mk,m₀⟩ := skipThree i k 0
    rcases (h k k₀).eq with a|⟨l,_,b,_,he⟩
    · exact (a.1 (e k ki k₀)).elim
    have hb : b = 0 := (mul_eq_zero.mp ((he m mk).symm.trans (e m mi m₀))).resolve_right (χ_ne _ _)
    exact (h.nonzero (by simpa [hb] using he 0 k₀.symm)).elim
  have hb : b = coeff D 0 := by simpa [χ_zero] using (he 0 hi.symm).symm
  subst b
  exact ⟨_,hl,ne,he⟩

end QuaternionComplexity.Rot
