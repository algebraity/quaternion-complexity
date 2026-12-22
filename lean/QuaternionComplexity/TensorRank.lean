import QuaternionComplexity.TensorRank.Quaternion
import QuaternionComplexity.Witness.Mul8
import Mathlib.Basic.Complex.Basic

/-! Exact ranks for quaternion multiplication and the five other bilinear
operations. The multiplication statements retain the `HasDecomposition` API of
`quaternion-complexity`. All six use the same unrestricted linear forms. -/
namespace QuaternionComplexity
open Quaternion
noncomputable section

/-- Quaternion multiplication over `R` is a sum of `n` terms, each the product of
a linear form in the first factor and a linear form in the second, times a fixed
quaternion. The tensor rank is the least such `n`. -/
def HasDecomposition (R : Type*) [CommRing R] (n : ℕ) : Prop :=
  HasTensorDecomposition R (fun x y : ℍ[R] => x * y) n

variable {F : Type*} [Field F] {n : ℕ}

theorem HasDecomposition.iff_formula :
    HasDecomposition F n ↔ Nonempty (Formula (hamilton (F := F)) n) :=
  (HasTensorDecomposition.iff_of_equiv (f := fun x y : ℍ[F] => x * y) (g := hamilton)
    (tuple F) (tuple F) (tuple F) fun x y => (hamilton_eq_mul x y).symm).trans
      hasTensorDecomposition_iff_formula

/-- A decomposition in coordinates gives one on quaternions. -/
theorem HasDecomposition.of_formula (d : Formula (hamilton (F := F)) n) :
    HasDecomposition F n :=
  iff_formula.mpr ⟨d⟩

/-- Any decomposition on quaternions gives one in coordinates. -/
theorem HasDecomposition.formula (h : HasDecomposition F n) :
    Nonempty (Formula (hamilton (F := F)) n) :=
  iff_formula.mp h

/-- Eight terms suffice over every field of characteristic zero. -/
theorem hasDecomposition_eight [CharZero F] : HasDecomposition F 8 :=
  .of_formula (Witness.mul8.formula Witness.mul8_correct)

/-- Over every ordered field, every decomposition has at least eight terms. -/
theorem HasDecomposition.eight_le [LinearOrder F] [IsStrictOrderedRing F]
    (h : HasDecomposition F n) : 8 ≤ n :=
  let ⟨d⟩ := h.formula
  Ordered.hamilton_rank d

/-- The tensor rank of quaternion multiplication over every ordered field is eight. -/
theorem tensorRank_ordered (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    IsLeast {n | HasDecomposition F n} 8 :=
  ⟨hasDecomposition_eight, fun _ h => h.eight_le⟩

/-- The tensor rank of the multiplication of the real quaternions is eight. -/
theorem tensorRank_real : IsLeast {n | HasDecomposition ℝ n} 8 :=
  tensorRank_ordered ℝ

/-- Over the complex numbers five terms suffice for the joint pure product. -/
theorem pureProduct_tensorRank_complex : HasTensorRank ℂ (pureProduct (F := ℂ)) 5 :=
  pureProduct_tensorRank_of_sum_sq ℂ ⟨Complex.I, 0, by simp [Complex.I_sq]⟩

open scoped Classical in
/-- All five basic bilinear operations over an arbitrary coefficient field.
The pure product and the commutator are the two ranks that depend on the field. -/
theorem tensorRanks_field (F : Type*) [Field F] :
    HasTensorRank F (pureCross (F := F)) 5 ∧
    HasTensorRank F (pureDot (F := F)) 3 ∧
    HasTensorRank F (pureProduct (F := F))
      (if (2 : F) ≠ 0 ∧ ∃ u v : F, u ^ 2 + v ^ 2 = -1 then 5 else 6) ∧
    HasTensorRank F (quaternionCommutator (F := F)) (if (2 : F) = 0 then 0 else 5) ∧
    HasTensorRank F (quaternionDot (F := F)) 4 := by
  refine ⟨pureCross_tensorRank F, pureDot_tensorRank F, pureProduct_tensorRank_field F, ?_,
    quaternionDot_tensorRank F⟩
  split
  next h => exact (commutator_tensorRank_of_two_eq_zero F h).of_iff quaternionCommutator_iff
  next h =>
    let : NeZero (2 : F) := ⟨h⟩
    exact quaternionCommutator_tensorRank F

/-- The six bilinear tensor ranks over an ordered field. -/
theorem tensorRanks_ordered (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    HasTensorRank F (fun x y : ℍ[F] => x * y) 8 ∧
    HasTensorRank F (pureCross (F := F)) 5 ∧
    HasTensorRank F (pureDot (F := F)) 3 ∧
    HasTensorRank F (pureProduct (F := F)) 6 ∧
    HasTensorRank F (quaternionCommutator (F := F)) 5 ∧
    HasTensorRank F (quaternionDot (F := F)) 4 :=
  ⟨tensorRank_ordered F, pureCross_tensorRank F, pureDot_tensorRank F,
    pureProduct_tensorRank F, quaternionCommutator_tensorRank F, quaternionDot_tensorRank F⟩

/-- The six bilinear tensor ranks over the real numbers. -/
theorem tensorRanks_real :
    HasTensorRank ℝ (fun x y : ℍ[ℝ] => x * y) 8 ∧
    HasTensorRank ℝ (pureCross (F := ℝ)) 5 ∧
    HasTensorRank ℝ (pureDot (F := ℝ)) 3 ∧
    HasTensorRank ℝ (pureProduct (F := ℝ)) 6 ∧
    HasTensorRank ℝ (quaternionCommutator (F := ℝ)) 5 ∧
    HasTensorRank ℝ (quaternionDot (F := ℝ)) 4 :=
  tensorRanks_ordered ℝ

end
end QuaternionComplexity
