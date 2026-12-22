import QuaternionComplexity.Split.Matrix
import QuaternionComplexity.Split.Division

/-! The tensor rank of quaternion multiplication over a field with `2 ≠ 0`.
It is seven when `-1` is a sum of two squares, where the quaternions are
isomorphic to the `2 × 2` matrices, and eight otherwise, where the sum of four
squares is anisotropic. -/
namespace QuaternionComplexity
open Quaternion

variable (F : Type*) [Field F]

open scoped Classical in
/-- Over a field with `2 ≠ 0`, quaternion multiplication has tensor rank seven
if `-1` is a sum of two squares and eight otherwise. -/
theorem hamilton_tensorRank_field (h2 : (2 : F) ≠ 0) :
    HasTensorRank F (fun x y : ℍ[F] => x * y)
      (if ∃ u v : F, u ^ 2 + v ^ 2 = -1 then 7 else 8) := by
  split
  next h => exact hamilton_tensorRank_of_sum_sq h2 h
  next h => exact hamilton_tensorRank_of_not_sum_sq h

theorem hamilton_tensorRank_seven_iff (h2 : (2 : F) ≠ 0) :
    HasTensorRank F (fun x y : ℍ[F] => x * y) 7 ↔ ∃ u v : F, u ^ 2 + v ^ 2 = -1 := by
  refine ⟨fun r => ?_, hamilton_tensorRank_of_sum_sq h2⟩
  by_contra h
  exact (by decide : (7 : ℕ) ≠ 8) (r.unique (hamilton_tensorRank_of_not_sum_sq h))

theorem hamilton_tensorRank_eight_iff (h2 : (2 : F) ≠ 0) :
    HasTensorRank F (fun x y : ℍ[F] => x * y) 8 ↔ ¬ ∃ u v : F, u ^ 2 + v ^ 2 = -1 := by
  refine ⟨fun r h => ?_, hamilton_tensorRank_of_not_sum_sq⟩
  exact (by decide : (7 : ℕ) ≠ 8) ((hamilton_tensorRank_of_sum_sq h2 h).unique r)

/-- Over the complex numbers quaternion multiplication has tensor rank seven. -/
theorem hamilton_tensorRank_complex : HasTensorRank ℂ (fun x y : ℍ[ℂ] => x * y) 7 :=
  hamilton_tensorRank_of_sum_sq two_ne_zero ⟨Complex.I, 0, by simp [Complex.I_sq]⟩

end QuaternionComplexity
