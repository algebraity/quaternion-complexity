import QuaternionComplexity.Hamilton.Ordered
import QuaternionComplexity.Coordinates
import QuaternionComplexity.Witness.Mul8
import Mathlib.Basic.Real.Basic

/-! The tensor rank of quaternion multiplication, stated for Mathlib's
quaternions. Over every ordered field, including ℝ and ℚ, the least number of
terms in a decomposition is eight: the program `Witness.mul8` gives eight terms,
and `Ordered.hamilton_rank` excludes fewer. -/
namespace QuaternionComplexity
open Quaternion
noncomputable section

/-- Quaternion multiplication over `R` is a sum of `n` terms, each the product of
a linear form in the first factor and a linear form in the second, times a fixed
quaternion. The tensor rank is the least such `n`. -/
def HasDecomposition (R : Type*) [CommRing R] (n : ℕ) : Prop :=
  ∃ (a b : Fin n → ℍ[R] →ₗ[R] R) (c : Fin n → ℍ[R]),
    ∀ x y : ℍ[R], x * y = ∑ t, (a t x * b t y) • c t

variable {F : Type*} [Field F] {n : ℕ}

/-- The coordinates of a quaternion in the order 1, i, j, k, as a linear equivalence. -/
abbrev tuple (F : Type*) [Field F] : ℍ[F] ≃ₗ[F] Vec 4 F :=
  QuaternionAlgebra.linearEquivTuple (-1) 0 (-1)

private theorem form_apply (φ : ℍ[F] →ₗ[F] F) (v : Vec 4 F) :
    pairing (fun i => φ ((tuple F).symm (axis i))) v = φ ((tuple F).symm v) := by
  have h := LinearMap.pi_apply_eq_sum_univ (φ ∘ₗ (tuple F).symm.toLinearMap) v
  simp only [LinearMap.coe_comp, Function.comp_apply, smul_eq_mul] at h
  refine Eq.trans ?_ h.symm
  rw [pairing]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem tuple_mul (x y : Vec 4 F) : tuple F ((tuple F).symm x * (tuple F).symm y) = hamilton x y := by
  have hx : equivTuple F ((tuple F).symm x) = x := (tuple F).apply_symm_apply x
  have hy : equivTuple F ((tuple F).symm y) = y := (tuple F).apply_symm_apply y
  have h := hamilton_eq_mul ((tuple F).symm x) ((tuple F).symm y)
  rw [hx, hy] at h
  exact h.symm

/-- A decomposition in coordinates is a decomposition of the product of quaternions. -/
theorem HasDecomposition.of_formula (d : Formula (hamilton (F := F)) n) : HasDecomposition F n := by
  refine ⟨fun t => innerLin (d.a t) ∘ₗ (tuple F).toLinearMap, fun t => innerLin (d.b t) ∘ₗ (tuple F).toLinearMap,
    fun t => (tuple F).symm (d.c t), fun x y => (tuple F).injective ?_⟩
  funext k
  have e := d.eval (tuple F x) (tuple F y) k
  have hm := tuple_mul (tuple F x) (tuple F y)
  simp only [LinearEquiv.symm_apply_apply] at hm
  rw [hm, ← e, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul, LinearEquiv.apply_symm_apply]
  rfl

/-- A decomposition of the product of quaternions is one in coordinates. -/
theorem HasDecomposition.formula (h : HasDecomposition F n) :
    Nonempty (Formula (hamilton (F := F)) n) := by
  obtain ⟨a, b, c, h⟩ := h
  refine ⟨⟨fun t i => a t ((tuple F).symm (axis i)), fun t i => b t ((tuple F).symm (axis i)),
    fun t => tuple F (c t), fun x y k => ?_⟩⟩
  simp only [form_apply]
  have e := congrArg (fun q => tuple F q k) (h ((tuple F).symm x) ((tuple F).symm y))
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
  rw [← tuple_mul, e]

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

end
end QuaternionComplexity
