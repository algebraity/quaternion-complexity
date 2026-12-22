import QuaternionComplexity.TensorRank.Coordinates

/-! The pure quaternions form the kernel of the real coordinate. Multiplying
two elements of this subspace can produce a nonzero real coordinate, so the
product takes values in the full quaternion algebra. -/
namespace QuaternionComplexity
open Quaternion
noncomputable section

/-- Quaternion coordinates in the order 1, i, j, k. -/
abbrev tuple (F : Type*) [Field F] : ℍ[F] ≃ₗ[F] Vec 4 F :=
  QuaternionAlgebra.linearEquivTuple (-1) 0 (-1)

/-- The subspace of Mathlib quaternions with zero real part. -/
def pureSubspace (F : Type*) [Field F] : Submodule F ℍ[F] :=
  LinearMap.ker (QuaternionAlgebra.reₗ (-1 : F) 0 (-1))

abbrev PureQuaternion (F : Type*) [Field F] := ↥(pureSubspace F)

variable {F : Type*} [Field F]

@[simp] theorem PureQuaternion.re_eq_zero (x : PureQuaternion F) : x.val.re = 0 :=
  x.property

/-- Project a quaternion onto its pure part. -/
def toPure (F : Type*) [Field F] : ℍ[F] →ₗ[F] PureQuaternion F where
  toFun q := ⟨q.im, rfl⟩
  map_add' x y := Subtype.ext (Quaternion.im_add x y)
  map_smul' a x := Subtype.ext (Quaternion.im_smul x a)

/-- Pure quaternion coordinates in the order i, j, k. -/
def pureTuple (F : Type*) [Field F] : PureQuaternion F ≃ₗ[F] Vec 3 F where
  toFun x := ![x.val.imI, x.val.imJ, x.val.imK]
  invFun v := ⟨⟨0, v 0, v 1, v 2⟩, rfl⟩
  left_inv x := Subtype.ext (Quaternion.ext _ _ x.re_eq_zero.symm rfl rfl rfl)
  right_inv v := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' a x := by funext i; fin_cases i <;> rfl

/-- The dot product on all four coordinates. -/
def quaternionDot (x y : ℍ[F]) : F := (star x * y).re

/-- The dot product on the imaginary subspace. -/
def pureDot (x y : PureQuaternion F) : F := quaternionDot x.val y.val

/-- Multiplication of pure quaternions, including the real part of the result. -/
def pureProduct (x y : PureQuaternion F) : ℍ[F] := x.val * y.val

/-- The imaginary part of the product, viewed as a pure quaternion. -/
def pureCross (x y : PureQuaternion F) : PureQuaternion F :=
  toPure F (pureProduct x y)

/-- The full quaternion commutator. -/
def quaternionCommutator (x y : ℍ[F]) : ℍ[F] := x * y - y * x

def pureCommutator (x y : PureQuaternion F) : ℍ[F] := quaternionCommutator x.val y.val

theorem pureProduct_coordinates (x y : PureQuaternion F) :
    tuple F (pureProduct x y) = imagProduct (pureTuple F x) (pureTuple F y) := by
  have e (v : PureQuaternion F) :
      (equivTuple F).symm (pureQ (pureTuple F v)) = v.val :=
    Quaternion.ext _ _ v.re_eq_zero.symm rfl rfl rfl
  rw [imagProduct_eq, e, e]
  rfl

theorem pureDot_eq_neg_re (x y : PureQuaternion F) :
    pureDot x y = -(pureProduct x y).re := by
  simp [pureDot, quaternionDot, pureProduct]
  ring

/-- The full product of pure quaternions contains the negative dot product
as its real part and the cross product as its imaginary part. -/
theorem pureProduct_split (x y : PureQuaternion F) :
    pureProduct x y = ↑(-pureDot x y) + (pureCross x y).val := by
  rw [pureDot_eq_neg_re, neg_neg]
  exact (Quaternion.re_add_im _).symm

theorem pureCommutator_eq (x y : PureQuaternion F) :
    pureCommutator x y = (2 : F) • (pureCross x y).val := by
  apply Quaternion.ext <;>
    simp [pureCommutator, quaternionCommutator, pureCross, toPure, pureProduct] <;> ring

theorem quaternionCommutator_eq (x y : ℍ[F]) :
    quaternionCommutator x y = pureCommutator (toPure F x) (toPure F y) := by
  change x * y - y * x = x.im * y.im - y.im * x.im
  apply Quaternion.ext <;> simp <;> ring

theorem pureDot_coordinates (x y : PureQuaternion F) :
    pureDot x y = pairing (pureTuple F x) (pureTuple F y) := by
  rw [pureDot_eq_neg_re]
  change -(tuple F (pureProduct x y) 0) = _
  rw [pureProduct_coordinates, show imagProduct _ _ 0 = _ from
    congrArg Prod.fst (imagProduct_split (pureTuple F x) (pureTuple F y)), neg_neg]

theorem pureCross_coordinates (x y : PureQuaternion F) :
    pureTuple F (pureCross x y) = cross (pureTuple F x) (pureTuple F y) := by
  change im (tuple F (pureProduct x y)) = _
  rw [pureProduct_coordinates]
  exact congrArg Prod.snd (imagProduct_split _ _)

/- The imaginary part and its inclusion are inverse on commutator values. -/
private def includeImag (F : Type*) [Field F] : Vec 3 F →ₗ[F] ℍ[F] :=
  (pureSubspace F).subtype ∘ₗ (pureTuple F).symm.toLinearMap

private def projectImag (F : Type*) [Field F] : ℍ[F] →ₗ[F] Vec 3 F :=
  (pureTuple F).toLinearMap ∘ₗ toPure F

private theorem include_commutator (x y : ℍ[F]) :
    includeImag F (commutator (tuple F x) (tuple F y)) = quaternionCommutator x y :=
  (tuple F).injective (commutator_eq_sub x y)

/-- Retaining the identically zero real output changes no decomposition length. -/
theorem quaternionCommutator_iff (n : ℕ) :
    HasTensorDecomposition F (quaternionCommutator (F := F)) n ↔
      HasTensorDecomposition F (commutator (F := F)) n := by
  constructor
  · intro h
    apply h.map (tuple F).symm.toLinearMap (tuple F).symm.toLinearMap (projectImag F)
    intro x y
    change projectImag F (quaternionCommutator ((tuple F).symm x) ((tuple F).symm y)) = _
    rw [← include_commutator, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    funext i
    fin_cases i <;> rfl
  intro h
  exact h.map (tuple F).toLinearMap (tuple F).toLinearMap (includeImag F) include_commutator

/-- The scalar parts of the two inputs do not affect the commutator. -/
theorem pureCommutator_iff (n : ℕ) :
    HasTensorDecomposition F (pureCommutator (F := F)) n ↔
      HasTensorDecomposition F (quaternionCommutator (F := F)) n := by
  constructor
  · intro h
    exact h.map (toPure F) (toPure F) LinearMap.id fun x y => (quaternionCommutator_eq x y).symm
  intro h
  exact h.map (pureSubspace F).subtype (pureSubspace F).subtype LinearMap.id fun _ _ => rfl

variable (F)

theorem pureDot_tensorRank : HasTensorRank F (pureDot (F := F)) 3 :=
  (pairing_tensorRank F 3).of_equiv (pureTuple F) (pureTuple F) (.refl F F) pureDot_coordinates

theorem quaternionDot_tensorRank : HasTensorRank F (quaternionDot (F := F)) 4 :=
  (pairing_tensorRank F 4).of_equiv (tuple F) (tuple F) (.refl F F)
    fun x y => (pairing_eq_re x y).symm

theorem pureCross_tensorRank : HasTensorRank F (pureCross (F := F)) 5 :=
  (cross_tensorRank F).of_equiv (pureTuple F) (pureTuple F) (pureTuple F) pureCross_coordinates

/-- The same cross product with output in the full quaternion algebra. -/
theorem pureCross_im_tensorRank :
    HasTensorRank F (fun x y : PureQuaternion F => (x.val * y.val).im) 5 := by
  apply (pureCross_tensorRank F).of_iff
  intro n
  constructor
  · exact fun h => h.map LinearMap.id LinearMap.id (toPure F) fun _ _ => rfl
  · exact fun h => h.map LinearMap.id LinearMap.id (pureSubspace F).subtype fun _ _ => rfl

theorem pureProduct_tensorRank [LinearOrder F] [IsStrictOrderedRing F] :
    HasTensorRank F (pureProduct (F := F)) 6 :=
  (imagProduct_tensorRank F).of_equiv (pureTuple F) (pureTuple F) (tuple F) pureProduct_coordinates

theorem pureProduct_tensorRank_of_sum_sq [NeZero (2 : F)] (h : ∃ u v : F, u ^ 2 + v ^ 2 = -1) :
    HasTensorRank F (pureProduct (F := F)) 5 :=
  (imagProduct_tensorRank_of_sum_sq F h).of_equiv
    (pureTuple F) (pureTuple F) (tuple F) pureProduct_coordinates

theorem pureProduct_tensorRank_charTwo [CharP F 2] : HasTensorRank F (pureProduct (F := F)) 6 :=
  (imagProduct_tensorRank_of_two_eq_zero F (by simpa using CharP.cast_eq_zero F 2)).of_equiv
    (pureTuple F) (pureTuple F) (tuple F) pureProduct_coordinates

open scoped Classical in
theorem pureProduct_tensorRank_field :
    HasTensorRank F (pureProduct (F := F))
      (if (2 : F) ≠ 0 ∧ ∃ u v : F, u ^ 2 + v ^ 2 = -1 then 5 else 6) :=
  (imagProduct_tensorRank_field F).of_equiv
    (pureTuple F) (pureTuple F) (tuple F) pureProduct_coordinates

theorem pureProduct_tensorRank_five_iff :
    HasTensorRank F (pureProduct (F := F)) 5 ↔
      (2 : F) ≠ 0 ∧ ∃ u v : F, u ^ 2 + v ^ 2 = -1 := by
  have r := pureProduct_tensorRank_field F
  split at r
  next h => exact iff_of_true r h
  next h => exact iff_of_false (fun e => (by decide : (5 : ℕ) ≠ 6) (e.unique r)) h

theorem pureProduct_tensorRank_six_iff :
    HasTensorRank F (pureProduct (F := F)) 6 ↔
      (2 : F) = 0 ∨ ¬ ∃ u v : F, u ^ 2 + v ^ 2 = -1 := by
  have r := pureProduct_tensorRank_field F
  split at r
  next h =>
    exact iff_of_false (fun e => (by decide : (5 : ℕ) ≠ 6) (r.unique e))
      (fun e => e.elim h.1 (fun no => no h.2))
  next h => exact iff_of_true r (or_iff_not_imp_left.mpr (fun h₂ hs => h ⟨h₂, hs⟩))

theorem quaternionCommutator_tensorRank [NeZero (2 : F)] :
    HasTensorRank F (quaternionCommutator (F := F)) 5 :=
  (commutator_tensorRank F).of_iff quaternionCommutator_iff

theorem quaternionCommutator_tensorRank_charTwo [CharP F 2] :
    HasTensorRank F (quaternionCommutator (F := F)) 0 :=
  (commutator_tensorRank_charTwo F).of_iff quaternionCommutator_iff

theorem pureCommutator_tensorRank [NeZero (2 : F)] :
    HasTensorRank F (pureCommutator (F := F)) 5 :=
  (quaternionCommutator_tensorRank F).of_iff pureCommutator_iff

theorem pureCommutator_tensorRank_charTwo [CharP F 2] :
    HasTensorRank F (pureCommutator (F := F)) 0 :=
  (quaternionCommutator_tensorRank_charTwo F).of_iff pureCommutator_iff

end
end QuaternionComplexity
