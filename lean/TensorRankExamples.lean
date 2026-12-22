import QuaternionComplexity.TensorRank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Quaternion
import Mathlib.LinearAlgebra.CrossProduct

/-! Examples using the public interface, including field-dependent ranks. -/
open QuaternionComplexity Quaternion

example : HasTensorRank ℝ (fun x y : ℍ[ℝ] => x * y) 8 :=
  tensorRanks_real.1

example : HasTensorRank ℝ (fun x y : PureQuaternion ℝ =>
    (⟨(x.val * y.val).im, rfl⟩ : PureQuaternion ℝ)) 5 :=
  pureCross_tensorRank ℝ

example : HasTensorRank ℝ (fun x y : PureQuaternion ℝ => (x.val * y.val).im) 5 :=
  pureCross_im_tensorRank ℝ

example : HasTensorRank ℝ (fun x y : PureQuaternion ℝ => (star x.val * y.val).re) 3 :=
  pureDot_tensorRank ℝ

example : HasTensorRank ℝ (fun x y : PureQuaternion ℝ => x.val * y.val) 6 :=
  pureProduct_tensorRank ℝ

example : HasTensorRank ℝ (fun x y : PureQuaternion ℝ => x.val * y.val - y.val * x.val) 5 :=
  pureCommutator_tensorRank ℝ

example : HasTensorRank ℝ (fun x y : ℍ[ℝ] => x * y - y * x) 5 :=
  quaternionCommutator_tensorRank ℝ

example : HasTensorRank ℚ (fun x y : ℍ[ℚ] => (star x * y).re) 4 :=
  quaternionDot_tensorRank ℚ

open scoped RealInnerProductSpace

example : HasTensorRank ℝ (fun x y : ℍ => ⟪x, y⟫) 4 := by
  convert quaternionDot_tensorRank ℝ using 1
  funext x y
  simp [Quaternion.inner_def, quaternionDot]

example : HasTensorRank ℝ (fun x y : PureQuaternion ℝ => ⟪x, y⟫) 3 := by
  convert pureDot_tensorRank ℝ using 1
  funext x y
  change ⟪x.val, y.val⟫ = pureDot x y
  simp [Quaternion.inner_def, pureDot, quaternionDot]

example (F : Type*) [Field F] (m : ℕ) :
    HasTensorRank F (fun x y : Fin m → F => dotProduct x y) m :=
  pairing_tensorRank F m

example (F : Type*) [Field F] :
    HasTensorRank F (fun x y : Fin 3 → F => crossProduct x y) 5 :=
  cross_tensorRank F

example : HasTensorDecomposition ℚ (pairing (n := 0) (F := ℚ)) 0 :=
  (pairing_tensorRank ℚ 0).1

example : ¬ HasTensorDecomposition ℝ (pureProduct (F := ℝ)) 5 := by
  rw [(pureProduct_tensorRank ℝ).decomposition_iff]
  decide

example : HasTensorDecomposition ℝ (pureProduct (F := ℝ)) 7 :=
  ((pureProduct_tensorRank ℝ).decomposition_iff 7).mpr (by decide)

example : HasTensorRank ℂ (fun x y : PureQuaternion ℂ => x.val * y.val) 5 :=
  pureProduct_tensorRank_complex

example : Nonempty (Formula (imagProduct (F := ℂ)) 5) :=
  ((imagProduct_tensorRank_of_sum_sq ℂ ⟨Complex.I, 0, by simp [Complex.I_sq]⟩).formula_iff 5).mpr
    le_rfl

example : HasTensorRank (ZMod 2) (pureProduct (F := ZMod 2)) 6 :=
  pureProduct_tensorRank_charTwo _

example : HasTensorRank (ZMod 2) (quaternionCommutator (F := ZMod 2)) 0 :=
  quaternionCommutator_tensorRank_charTwo _

example : HasTensorRank (ZMod 2) (pureCross (F := ZMod 2)) 5 :=
  pureCross_tensorRank _

example : HasTensorRank (ZMod 3) (pureProduct (F := ZMod 3)) 5 :=
  (pureProduct_tensorRank_five_iff _).mpr ⟨by decide, 1, 1, by decide⟩
