import QuaternionComplexity.Split.Strassen
import QuaternionComplexity.TensorRank

/-! If `2 ≠ 0` and `u² + v² = -1` in `F`, then the Hamilton quaternions over `F`
are isomorphic to the `2 × 2` matrices. The isomorphism sends `i` to
`!![0, -1; 1, 0]` and `j` to `!![u, v; v, -u]`; these matrices square to `-1`
and anticommute, and their product `!![-v, u; u, v]` is the image of `k`. A
linear isomorphism that respects multiplication preserves every decomposition
length, so quaternion multiplication has the tensor rank seven of `2 × 2`
matrix multiplication. -/
namespace QuaternionComplexity
open Quaternion

variable {F : Type*} [Field F]

/-- The matrix of a quaternion `a + b i + c j + d k` under the isomorphism. -/
def splitMatrix (u v : F) (q : ℍ[F]) : Matrix (Fin 2) (Fin 2) F :=
  !![q.re + u * q.imJ - v * q.imK, -q.imI + v * q.imJ + u * q.imK;
    q.imI + v * q.imJ + u * q.imK, q.re - u * q.imJ + v * q.imK]

/-- The quaternion of a matrix. It inverts `splitMatrix u v` because the
system for the `j` and `k` coordinates has determinant `u² + v² = -1`. -/
def splitQuaternion (u v : F) (M : Matrix (Fin 2) (Fin 2) F) : ℍ[F] :=
  let p := 2⁻¹ * (M 0 0 - M 1 1)
  let s := 2⁻¹ * (M 0 1 + M 1 0)
  ⟨2⁻¹ * (M 0 0 + M 1 1), 2⁻¹ * (M 1 0 - M 0 1), -(u * p) - v * s, v * p - u * s⟩

theorem splitMatrix_mul {u v : F} (h : u ^ 2 + v ^ 2 = -1) (x y : ℍ[F]) :
    splitMatrix u v (x * y) = splitMatrix u v x * splitMatrix u v y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [splitMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (-(x.imJ * y.imJ) - x.imK * y.imK) * h
  · linear_combination (-(x.imJ * y.imK) + y.imJ * x.imK) * h
  · linear_combination (x.imJ * y.imK - y.imJ * x.imK) * h
  · linear_combination (-(x.imJ * y.imJ) - x.imK * y.imK) * h

/-- The linear isomorphism between `ℍ[F]` and the `2 × 2` matrices. -/
def splitEquiv {u v : F} (h2 : (2 : F) ≠ 0) (h : u ^ 2 + v ^ 2 = -1) :
    ℍ[F] ≃ₗ[F] Matrix (Fin 2) (Fin 2) F where
  toFun := splitMatrix u v
  invFun := splitQuaternion u v
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [splitMatrix] <;> ring
  map_smul' c x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [splitMatrix] <;> ring
  left_inv q := by
    have ht : (2 : F) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
    ext <;> simp [splitMatrix, splitQuaternion]
    · linear_combination q.re * ht
    · linear_combination q.imI * ht
    · linear_combination (-(q.imJ * 2 * 2⁻¹)) * h + q.imJ * ht
    · linear_combination (-(q.imK * 2 * 2⁻¹)) * h + q.imK * ht
  right_inv M := by
    have ht : (2 : F) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [splitMatrix, splitQuaternion]
    · linear_combination (-(2⁻¹ * (M 0 0 - M 1 1))) * h + M 0 0 * ht
    · linear_combination (-(2⁻¹ * (M 0 1 + M 1 0))) * h + M 0 1 * ht
    · linear_combination (-(2⁻¹ * (M 0 1 + M 1 0))) * h + M 1 0 * ht
    · linear_combination (2⁻¹ * (M 0 0 - M 1 1)) * h + M 1 1 * ht

/-- When `2 ≠ 0` and `-1` is a sum of two squares, quaternion multiplication
has tensor rank seven. -/
theorem hamilton_tensorRank_of_sum_sq (h2 : (2 : F) ≠ 0)
    (h : ∃ u v : F, u ^ 2 + v ^ 2 = -1) :
    HasTensorRank F (fun x y : ℍ[F] => x * y) 7 := by
  obtain ⟨u, v, h⟩ := h
  exact (matrix_two_tensorRank F).of_equiv (splitEquiv h2 h) (splitEquiv h2 h)
    (splitEquiv h2 h) fun x y => splitMatrix_mul h x y

end QuaternionComplexity
