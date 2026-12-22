import QuaternionComplexity.Inner.Basic
import Mathlib.LinearAlgebra.Basis.Bilinear

/-! Extending the coefficient field. A field extension `K` of `F` maps each
quaternion over `F` to the quaternion over `K` with the same coordinates.
A decomposition of the inner product over `F` gives one over `K` of the same
length, with the mapped output quaternions. Both sides are bilinear over
`K`, so it suffices to compare them on pairs of coordinate vectors, where the
identity is the image of the identity over `F`. -/
namespace QuaternionComplexity
open Quaternion

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

variable (K) in
/-- Map the four coordinates of a quaternion along `F → K`. -/
def quatMap : ℍ[F] →+* ℍ[K] where
  toFun x := ⟨algebraMap F K x.re, algebraMap F K x.imI, algebraMap F K x.imJ,
    algebraMap F K x.imK⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp <;> ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

@[simp] theorem quatMap_re (x : ℍ[F]) : (quatMap K x).re = algebraMap F K x.re := rfl
@[simp] theorem quatMap_imI (x : ℍ[F]) : (quatMap K x).imI = algebraMap F K x.imI := rfl
@[simp] theorem quatMap_imJ (x : ℍ[F]) : (quatMap K x).imJ = algebraMap F K x.imJ := rfl
@[simp] theorem quatMap_imK (x : ℍ[F]) : (quatMap K x).imK = algebraMap F K x.imK := rfl

theorem quatMap_star (x : ℍ[F]) : quatMap K (star x) = star (quatMap K x) := by
  ext <;> simp

theorem quatMap_smul (c : F) (x : ℍ[F]) :
    quatMap K (c • x) = algebraMap F K c • quatMap K x := by
  ext <;> simp [Algebra.smul_def]

/-- The coordinate basis of `n`-tuples of quaternions. -/
noncomputable abbrev tupleBasis (R : Type*) [Field R] (n : ℕ) :
    Module.Basis (Σ _ : Fin n, Fin 4) R (Fin n → ℍ[R]) :=
  Pi.basis fun _ => QuaternionAlgebra.basisOneIJK (-1) 0 (-1)

theorem tupleBasis_map (n : ℕ) (j : Σ _ : Fin n, Fin 4) :
    tupleBasis K n j = fun i => quatMap K (tupleBasis F n j i) := by
  classical
  obtain ⟨i₀, k⟩ := j
  funext i
  simp only [Pi.basis_apply, Pi.single_apply]
  split
  · subst i
    simp only [QuaternionAlgebra.basisOneIJK, Module.Basis.coe_ofEquivFun,
      QuaternionAlgebra.coe_linearEquivTuple_symm]
    fin_cases k <;> ext <;> simp
  · simp

/-- A decomposition of the inner product over `F` gives one over the extension
`K` with the same number of terms and the mapped output quaternions. -/
theorem quaternionInner_baseChange {n r : ℕ}
    (a b : Fin r → (Fin n → ℍ[F]) →ₗ[F] F) (c : Fin r → ℍ[F])
    (h : ∀ p q, quaternionInner n p q = ∑ t, (a t p * b t q) • c t) :
    ∃ a' b' : Fin r → (Fin n → ℍ[K]) →ₗ[K] K,
      ∀ p q, quaternionInner n p q = ∑ t, (a' t p * b' t q) • quatMap K (c t) := by
  let bK := tupleBasis K n
  let bF := tupleBasis F n
  let a' : Fin r → (Fin n → ℍ[K]) →ₗ[K] K :=
    fun t => bK.constr K fun j => algebraMap F K (a t (bF j))
  let b' : Fin r → (Fin n → ℍ[K]) →ₗ[K] K :=
    fun t => bK.constr K fun j => algebraMap F K (b t (bF j))
  refine ⟨a', b', ?_⟩
  let B : (Fin n → ℍ[K]) →ₗ[K] (Fin n → ℍ[K]) →ₗ[K] ℍ[K] :=
    LinearMap.mk₂ K (fun p q => ∑ t, (a' t p * b' t q) • quatMap K (c t))
      (fun p p' q => by simp [add_mul, add_smul, Finset.sum_add_distrib])
      (fun x p q => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_smul, smul_eq_mul, smul_smul, mul_assoc])
      (fun p q q' => by simp [mul_add, add_smul, Finset.sum_add_distrib])
      (fun x p q => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_smul, smul_eq_mul, smul_smul, mul_left_comm])
  have hB : innerLinear K n = B := by
    refine LinearMap.ext_basis bK bK fun j j' => ?_
    have e : ∀ x y : Fin n → ℍ[F], quaternionInner n (fun i => quatMap (F := F) K (x i))
        (fun i => quatMap K (y i)) = quatMap K (quaternionInner n x y) := by
      intro x y
      simp [quaternionInner, map_sum, quatMap_star]
    have lhs : quaternionInner n (bK j) (bK j') = quatMap K (quaternionInner n (bF j) (bF j')) := by
      rw [tupleBasis_map (F := F) n j, tupleBasis_map (F := F) n j', e]
    change quaternionInner n (bK j) (bK j') = ∑ t, (a' t (bK j) * b' t (bK j')) • _
    rw [lhs, h, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [quatMap_smul, map_mul]
    simp only [a', b', Module.Basis.constr_basis]
  intro p q
  exact LinearMap.congr_fun₂ hB p q

end QuaternionComplexity
