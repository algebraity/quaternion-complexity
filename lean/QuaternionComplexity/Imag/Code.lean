import QuaternionComplexity.Imag.Reduction

/-! Balanced ternary labels for vectors up to sign. Labels 1, 3, 9,
and 27 are the four coordinate axes. Label zero allows a gate or an
entire term to vanish under reduction. -/
namespace QuaternionComplexity.Imag
open Finset

abbrev U := Vec 3 K
abbrev W := Vec 4 K
abbrev Small (m : ℕ) := m = 3 ∨ m = 4
variable {m : ℕ}

def mid (m : ℕ) := (3^m - 1) / 2

def digit (m r i : ℕ) : K := (((r + mid m) / 3^i % 3 : ℕ) : K) - 1

def pt (m r : ℕ) : Vec m K := fun i => digit m r i.val

def balanced (x : Vec m K) : ℕ := ∑ i, (x i + 1).val * 3^i.val

def label (x : Vec m K) : ℕ := balanced x - mid m + (mid m - balanced x)

set_option maxHeartbeats 2000000 in
theorem canonical (sm : Small m) (x : Vec m K) :
    label x ≤ mid m ∧ (x = pt m (label x) ∨ x = -pt m (label x)) := by
  rcases sm with rfl|rfl <;> revert x <;> decide +kernel

theorem zero_label (sm : Small m) (x : Vec m K) : label x = 0 ↔ x = 0 := by
  rcases sm with rfl|rfl <;> revert x <;> decide +kernel

theorem neg_label (sm : Small m) (x : Vec m K) : label (-x) = label x := by
  rcases sm with rfl|rfl <;> revert x <;> decide +kernel

theorem axis_label (sm : Small m) (i : Fin m) : label (axis i) = 3^i.val := by
  rcases sm with rfl|rfl <;> revert i <;> decide +kernel

theorem label_smul (sm : Small m) {a : K} (ha : a ≠ 0) (x : Vec m K) :
    label (a • x) = label x := by
  rcases (show ∀ u : K, u ≠ 0 → u = 1 ∨ u = -1 by decide) a ha with rfl|rfl
  · rw [one_smul]
  rw [neg_one_smul,neg_label sm]

theorem canon_smul (sm : Small m) (x : Vec m K) :
    ∃ a : K, a ≠ 0 ∧ x = a • pt m (label x) := by
  rcases (canonical sm x).2 with e|e
  · exact ⟨1,one_ne_zero,by rw [one_smul];exact e⟩
  exact ⟨-1,by decide,by rw [neg_one_smul];exact e⟩

theorem same_label (sm : Small m) {x y : Vec m K} (he : label x = label y) :
    ∃ a : K, a ≠ 0 ∧ x = a • y := by
  obtain ⟨a,ha,hx⟩ := canon_smul sm x
  obtain ⟨b,hb,hy⟩ := canon_smul sm y
  rw [he,← (inv_smul_eq_iff₀ hb).mpr hy] at hx
  exact ⟨a*b⁻¹,mul_ne_zero ha (inv_ne_zero hb),by rw [mul_smul];exact hx⟩

end QuaternionComplexity.Imag
