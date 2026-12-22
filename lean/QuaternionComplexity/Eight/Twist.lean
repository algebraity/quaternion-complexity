import QuaternionComplexity.Eight.Orthogonal

/-! On a perpendicular triple the inverse of the middle multiplication
makes the two outer multiplications anticommute. Its image on y is along
the fourth direction multiplied by y. -/
noncomputable section
namespace QuaternionComplexity.H

variable {p q r s y : V}

def twist (r q s y : V) := K r (K (K s y) q)

theorem twist_first (h : pairing r q = 0) (s y : V) :
    twist r q s y = -twist q r s y := by
  apply eq_neg_of_add_eq_zero_left
  simpa only [twist,h,mul_zero,zero_smul] using cross_undo' r q (K s y)

theorem twist_last (h : pairing s q = 0) (r y : V) :
    twist r q s y = -twist r s q y := by
  apply eq_neg_of_add_eq_zero_left
  simpa only [twist,K_add,h,mul_zero,zero_smul,K_zero] using
    congrArg (K r) (cross_undo s q y)

theorem twist_anti (a : pairing r q = 0) (b : pairing s q = 0) (c : pairing r s = 0) (y : V) :
    twist r q s y = -twist s q r y := by
  rw [twist_last b,twist_first c,twist_last a,neg_neg]

theorem twist_orth (h : pairing s q = 0) (r y : V) :
    pairing (K r y) (twist r q s y) = 0 := by
  rw [twist,paired_K,pairing_comm y,cyclic,K_paired,flip h,mul_zero,mul_zero]

theorem Quad.twist_nonzero (h : Quad p q r s) (ny : y ≠ 0) {u : V}
    (hu : pairing (K p y) u ≠ 0) :
    pairing (twist r q s y) u ≠ pairing (twist s q r y) u := by
  have a : pairing (K q y) (twist r q s y) = 0 := by
    rw [twist_first (flip h.qr),← neg_one_smul ℚ,pairing_smul_right,
      twist_orth (flip h.rs),mul_zero]
  have b : pairing (K s y) (twist r q s y) = 0 := by
    rw [twist_anti (flip h.qr) (flip h.qs) h.rs,← neg_one_smul ℚ,pairing_smul_right,
      twist_orth (flip h.qr),mul_zero]
  obtain ⟨t,ht⟩ := (h.rot.mulRight ny).span a (twist_orth (flip h.qs) r y) b
  have nz : t ≠ 0 := by
    intro e
    rw [e,zero_smul] at ht
    exact ny (cancel h.ns (cancel' h.nq (cancel h.nr ht)))
  intro eq
  rw [twist_anti (flip h.qs) (flip h.qr) (flip h.rs),← neg_one_smul ℚ,
    pairing_smul_left,ht,pairing_smul_left] at eq
  exact mul_ne_zero nz hu (by linarith)

end QuaternionComplexity.H
