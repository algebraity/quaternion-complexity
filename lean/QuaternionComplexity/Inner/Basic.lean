import QuaternionComplexity.TensorRank

/-! The quaternionic inner product of two `n`-tuples of quaternions is
`∑ i, star (p i) * q i`. Its format is `4n × 4n × 4`. Applying an eight-term
decomposition of quaternion multiplication to each summand, with the first
factor conjugated, gives a decomposition with `8n` terms. -/
namespace QuaternionComplexity
open Quaternion

section
variable {R : Type*} [CommRing R]

/-- The quaternionic inner product `∑ i, star (p i) * q i` of two `n`-tuples. -/
def quaternionInner (n : ℕ) (p q : Fin n → ℍ[R]) : ℍ[R] := ∑ i, star (p i) * q i

variable (R) in
/-- Quaternion conjugation as a linear map over the coefficient ring. -/
def starLin : ℍ[R] →ₗ[R] ℍ[R] where
  toFun := star
  map_add' := star_add
  map_smul' := star_smul

variable (R) in
/-- The quaternionic inner product as a bilinear map. -/
def innerLinear (n : ℕ) : (Fin n → ℍ[R]) →ₗ[R] (Fin n → ℍ[R]) →ₗ[R] ℍ[R] :=
  LinearMap.mk₂ R (quaternionInner n)
    (fun p p' q => by simp [quaternionInner, add_mul, Finset.sum_add_distrib])
    (fun c p q => by simp [quaternionInner, Finset.smul_sum])
    (fun p q q' => by simp [quaternionInner, mul_add, Finset.sum_add_distrib])
    (fun c p q => by simp [quaternionInner, Finset.smul_sum])

@[simp] theorem innerLinear_apply (n : ℕ) (p q : Fin n → ℍ[R]) :
    innerLinear R n p q = quaternionInner n p q := rfl
end

variable {F : Type*} [Field F]

/-- Over every field of characteristic zero the inner product of `n`-tuples
has a decomposition with `8n` terms: one eight-term decomposition of
quaternion multiplication for each pair `(star (p i), q i)`. -/
theorem quaternionInner_decomposition [CharZero F] (n : ℕ) :
    HasTensorDecomposition F (quaternionInner (R := F) n) (8 * n) := by
  obtain ⟨a, b, c, h⟩ := hasDecomposition_eight (F := F)
  let e : Fin 8 × Fin n ≃ Fin (8 * n) := finProdFinEquiv
  refine ⟨fun t => a (e.symm t).1 ∘ₗ starLin F ∘ₗ LinearMap.proj (e.symm t).2,
    fun t => b (e.symm t).1 ∘ₗ LinearMap.proj (e.symm t).2,
    fun t => c (e.symm t).1, fun p q => ?_⟩
  change _ = ∑ t, ((a (e.symm t).1 (star (p (e.symm t).2))) * b (e.symm t).1 (q (e.symm t).2)) •
    c (e.symm t).1
  rw [Equiv.sum_comp e.symm (fun x => ((a x.1 (star (p x.2))) * b x.1 (q x.2)) • c x.1),
    Fintype.sum_prod_type, Finset.sum_comm]
  simp only [quaternionInner]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact h (star (p i)) (q i)

end QuaternionComplexity
