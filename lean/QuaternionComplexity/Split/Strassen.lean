import QuaternionComplexity.Split.Lower

/-! Strassen's algorithm multiplies two `2 × 2` matrices with seven products
whose linear forms have coefficients `0` and `±1`, so it is valid over every
commutative ring. Together with the lower bound of `Split.Lower`, the tensor
rank of `2 × 2` matrix multiplication over every field is seven. -/
namespace QuaternionComplexity

variable {R : Type*} [CommRing R]

/-- The linear form `X ↦ ∑ i j, P i j * X i j` on `2 × 2` matrices. -/
def entryForm (P : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R →ₗ[R] R where
  toFun X := P 0 0 * X 0 0 + P 0 1 * X 0 1 + P 1 0 * X 1 0 + P 1 1 * X 1 1
  map_add' X Y := by simp only [Matrix.add_apply]; ring
  map_smul' c X := by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Coefficients of the left factors `A₁₁ + A₂₂`, `A₂₁ + A₂₂`, `A₁₁`, `A₂₂`,
`A₁₁ + A₁₂`, `A₂₁ - A₁₁` and `A₁₂ - A₂₂`. -/
def strassenLeft : Fin 7 → Matrix (Fin 2) (Fin 2) R :=
  ![!![1, 0; 0, 1], !![0, 0; 1, 1], !![1, 0; 0, 0], !![0, 0; 0, 1],
    !![1, 1; 0, 0], !![-1, 0; 1, 0], !![0, 1; 0, -1]]

/-- Coefficients of the right factors `B₁₁ + B₂₂`, `B₁₁`, `B₁₂ - B₂₂`,
`B₂₁ - B₁₁`, `B₂₂`, `B₁₁ + B₁₂` and `B₂₁ + B₂₂`. -/
def strassenRight : Fin 7 → Matrix (Fin 2) (Fin 2) R :=
  ![!![1, 0; 0, 1], !![1, 0; 0, 0], !![0, 1; 0, -1], !![-1, 0; 1, 0],
    !![0, 0; 0, 1], !![1, 1; 0, 0], !![0, 0; 1, 1]]

/-- The output matrix to which each of the seven products contributes. -/
def strassenOut : Fin 7 → Matrix (Fin 2) (Fin 2) R :=
  ![!![1, 0; 0, 1], !![0, 0; 1, -1], !![0, 1; 0, 1], !![1, 0; 1, 0],
    !![-1, 1; 0, 0], !![0, 0; 0, 1], !![1, 0; 0, 0]]

/-- Strassen's algorithm: seven products suffice over every commutative ring. -/
theorem matrix_two_decomposition_seven :
    HasTensorDecomposition R (fun X Y : Matrix (Fin 2) (Fin 2) R => X * Y) 7 := by
  refine ⟨fun t => entryForm (strassenLeft t), fun t => entryForm (strassenRight t),
    strassenOut, fun X Y => ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_succ, entryForm, strassenLeft, strassenRight, strassenOut,
      Matrix.mul_apply] <;> ring

/-- The tensor rank of `2 × 2` matrix multiplication over every field is seven. -/
theorem matrix_two_tensorRank (F : Type*) [Field F] :
    HasTensorRank F (fun X Y : Matrix (Fin 2) (Fin 2) F => X * Y) 7 :=
  ⟨matrix_two_decomposition_seven, fun _ h => matrix_two_seven_le h⟩

end QuaternionComplexity
