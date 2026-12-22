import QuaternionComplexity.Rot.Demand

/-! A fourth direction that gives all three targets in one gate each
has exactly one sign different from the other three. All three axes
outside that coordinate must have been available. -/
namespace QuaternionComplexity.Rot

def flip (i : Fin 4) : V := χ 0 - (2:ℚ) • axis i

theorem flip_val : ∀ i j, flip i j = if i = j then (-1:ℚ) else 1 := by decide +kernel
theorem flip_ne : ∀ i j, flip i j ≠ 0 := by decide +kernel

theorem corners : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
    χ 3 a = χ 3 b → χ 2 a = χ 2 c → χ 1 b = χ 1 c →
    ∃ k : Fin 4, (∀ i, i ≠ k → i = a ∨ i = b ∨ i = c) ∧
    coeff (flip k) 0 = 2 ∧ coeff (flip k) 1 = 2 * χ 1 b ∧
    coeff (flip k) 2 = 2 * χ 2 a ∧ coeff (flip k) 3 = 2 * χ 3 a := by decide +kernel

variable {A : Fin 4 → Prop} {D : V} {i : Fin 4}

theorem Demand.flip (h : Demand A D) :
    ∃ k, (∀ l, l ≠ k → A l) ∧ Present (Rot.flip k) D := by
  obtain ⟨a,ha,na,ea⟩ := h.axis (i := 1) (by decide)
  obtain ⟨b,hb,nb,eb⟩ := h.axis (i := 2) (by decide)
  obtain ⟨c,hc,_,ec⟩ := h.axis (i := 3) (by decide)
  have ab : a ≠ b := by rintro rfl;exact na (eb 1 (by decide))
  have ac : a ≠ c := by rintro rfl;exact na (ec 1 (by decide))
  have bc : b ≠ c := by rintro rfl;exact nb (ec 2 (by decide))
  obtain ⟨k,all,e₀,e₁,e₂,e₃⟩ := corners a b c ab ac bc
    (mul_left_cancel₀ h.nonzero ((ea 3 (by decide)).symm.trans (eb 3 (by decide))))
    (mul_left_cancel₀ h.nonzero ((ea 2 (by decide)).symm.trans (ec 2 (by decide))))
    (mul_left_cancel₀ h.nonzero ((eb 1 (by decide)).symm.trans (ec 1 (by decide))))
  refine ⟨k,?_,coeff D 0/2,div_ne_zero h.nonzero (by decide),?_⟩
  · intro i hi
    rcases all i hi with rfl|rfl|rfl <;> assumption
  apply coeff_inj
  intro i
  rw [coeff_scale]
  fin_cases i
  · change coeff D 0 = _ * coeff _ 0
    rw [e₀];ring
  · change coeff D 1 = _ * coeff _ 1
    rw [eb 1 (by decide),e₁];ring
  · change coeff D 2 = _ * coeff _ 2
    rw [ea 2 (by decide),e₂];ring
  change coeff D 3 = _ * coeff _ 3
  rw [ea 3 (by decide),e₃];ring

theorem no_positive (v : Present (flip i) D) (h : ∀ j, 0 ≤ D j) : False := by
  obtain ⟨a,ha,rfl⟩ := v
  obtain ⟨j,hj,_⟩ := skipTwo i i
  have x : a ≤ 0 := by simpa [flip_val] using h i
  have y : 0 ≤ a := by simpa [flip_val,hj.symm] using h j
  exact ha (le_antisymm x y)

end QuaternionComplexity.Rot
