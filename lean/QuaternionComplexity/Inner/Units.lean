import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.LinearCombination

/-! A counting argument for decompositions of bilinear maps that carry a
system of matrix units. It is Shitov's argument for the lower bound `7m/2` on
the rank of the product of a `2 × 2` matrix and a `2 × m` matrix, in the form
given by J. Yang (arXiv:2609.14393, Section 2), stated here without matrices.

A decomposition of length `r` writes `Ψ a m` as `∑ t, (α t a * β t m) • b t`.
For a fixed `a`, the coefficient vector `t ↦ α t a * β t m` is the diagonal
matrix of the values `α t a` applied to the vector of the values `β t m`.
Diagonal matrices commute, and the diagonal matrix of an element `e₀` with
no zero value is invertible. These two facts produce `3 · dim U` independent
vectors in two copies of the kernel of `s ↦ ∑ t, s t • b t`. -/
namespace QuaternionComplexity

open Module

variable {K A M N ι : Type*} [Field K] [AddCommGroup A] [Module K A]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M] [AddCommGroup N] [Module K N]
  [Fintype ι]

/-- Let `Ψ a m = ∑ t, (α t a * β t m) • b t` for all `a` and `m`. Suppose
that `Ψ a₁` is injective, that `e₀` has no zero value under the forms `α t`,
and that a subspace `U` and a linear map `g` satisfy the relations below.
In the product of a `2 × 2` matrix and a `2 × m` matrix, `U` is the set of
matrices with zero top row, the elements `e₀, e₁, e₂` are the matrix units
`E₀₀, E₀₁, E₁₀`, and `g` is multiplication by `E₀₁`. Then three times the
dimension of `U`, plus twice the dimension of the whole space, is at most
twice the length of the decomposition. -/
theorem units_bound (α : ι → A →ₗ[K] K) (β : ι → M →ₗ[K] K) (b : ι → N)
    (Ψ : A → M → N) (dec : ∀ a m, ∑ t, (α t a * β t m) • b t = Ψ a m)
    (a₁ : A) (h₁ : ∀ m, Ψ a₁ m = 0 → m = 0)
    (e₀ e₁ e₂ : A) (unit : ∀ t, α t e₀ ≠ 0)
    (U : Submodule K M) (g : M →ₗ[K] M)
    (h₀ : ∀ u ∈ U, Ψ e₀ u = 0) (h₂ : ∀ u ∈ U, Ψ e₂ u = 0)
    (shift : ∀ u ∈ U, Ψ e₁ u = Ψ e₀ (g u))
    (sep : ∀ u ∈ U, ∀ v ∈ U, Ψ e₂ (g u) = Ψ e₁ v → u = 0) :
    3 * finrank K U + 2 * finrank K M ≤ 2 * Fintype.card ι := by
  -- The map `W` sends a coefficient vector to its combination of the `b t`.
  let W : (ι → K) →ₗ[K] N :=
    { toFun := fun s => ∑ t, s t • b t
      map_add' := fun s s' => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c s => by simp [Finset.smul_sum, smul_smul] }
  -- `κ a m` is the coefficient vector of `Ψ a m`.
  let κ (a : A) : M →ₗ[K] (ι → K) := LinearMap.pi fun t => α t a • β t
  have hWκ (a : A) (m : M) : W (κ a m) = Ψ a m := dec a m
  have Ψneg (a : A) (m : M) : Ψ a (-m) = -Ψ a m := by
    rw [← dec, ← dec, ← Finset.sum_neg_distrib]
    simp
  -- If all values `β t m` vanish, then `m = 0`.
  have zero_of_β (m : M) (hm : ∀ t, β t m = 0) : m = 0 :=
    h₁ m (by rw [← dec]; simp [hm])
  -- The two components of the injection.
  let φ₁ : U × U × U →ₗ[K] (ι → K) :=
    κ e₂ ∘ₗ U.subtype ∘ₗ LinearMap.fst K U (U × U) +
      κ e₀ ∘ₗ U.subtype ∘ₗ LinearMap.fst K U U ∘ₗ LinearMap.snd K U (U × U)
  let φ₂ : U × U × U →ₗ[K] (ι → K) :=
    κ e₁ ∘ₗ U.subtype ∘ₗ LinearMap.fst K U (U × U) -
      κ e₀ ∘ₗ g ∘ₗ U.subtype ∘ₗ LinearMap.fst K U (U × U) +
      κ e₀ ∘ₗ U.subtype ∘ₗ LinearMap.snd K U U ∘ₗ LinearMap.snd K U (U × U)
  have hφ₁ (x : U × U × U) (t : ι) :
      φ₁ x t = α t e₂ * β t x.1 + α t e₀ * β t x.2.1 := rfl
  have hφ₂ (x : U × U × U) (t : ι) :
      φ₂ x t = α t e₁ * β t x.1 - α t e₀ * β t (g x.1) + α t e₀ * β t x.2.2 := rfl
  have k₁ (x : U × U × U) : φ₁ x ∈ LinearMap.ker W := by
    rw [LinearMap.mem_ker]
    change W (κ e₂ x.1 + κ e₀ x.2.1) = 0
    rw [map_add, hWκ, hWκ, h₂ _ x.1.2, h₀ _ x.2.1.2, add_zero]
  have k₂ (x : U × U × U) : φ₂ x ∈ LinearMap.ker W := by
    rw [LinearMap.mem_ker]
    change W (κ e₁ x.1 - κ e₀ (g x.1) + κ e₀ x.2.2) = 0
    rw [map_add, map_sub, hWκ, hWκ, hWκ, shift _ x.1.2, h₀ _ x.2.2.2, sub_self, add_zero]
  let φ : U × U × U →ₗ[K] LinearMap.ker W × LinearMap.ker W :=
    (LinearMap.codRestrict _ φ₁ k₁).prod (LinearMap.codRestrict _ φ₂ k₂)
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨u, v, v'⟩ hx
    have e₁' : ∀ t, α t e₂ * β t u + α t e₀ * β t v = 0 := fun t => by
      have := congrArg (fun y => (y.1 : ι → K) t) hx
      simpa [φ, hφ₁] using this
    have e₂' : ∀ t, α t e₁ * β t u - α t e₀ * β t (g u) + α t e₀ * β t v' = 0 := fun t => by
      have := congrArg (fun y => (y.2 : ι → K) t) hx
      simpa [φ, hφ₂] using this
    -- Commuting the diagonal matrices and cancelling the one of `e₀`.
    have key : ∀ t, α t e₁ * β t v + α t e₂ * β t (g u) - α t e₂ * β t v' = 0 := fun t => by
      apply mul_left_cancel₀ (unit t)
      linear_combination α t e₁ * e₁' t - α t e₂ * e₂' t
    have sum : Ψ e₁ v + Ψ e₂ (g u) - Ψ e₂ v' = 0 := by
      rw [← dec, ← dec, ← dec, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      simp only [← add_smul, ← sub_smul, key, zero_smul, Finset.sum_const_zero]
    rw [h₂ _ v'.2, sub_zero] at sum
    have hu : (u : M) = 0 := sep _ u.2 _ (neg_mem v.2) (by
      rw [Ψneg]
      exact eq_neg_of_add_eq_zero_right sum)
    have hv : (v : M) = 0 := by
      apply zero_of_β
      intro t
      have := e₁' t
      simp only [hu, map_zero, mul_zero, zero_add] at this
      exact (mul_eq_zero.mp this).resolve_left (unit t)
    have hv' : (v' : M) = 0 := by
      apply zero_of_β
      intro t
      have := e₂' t
      simp only [hu, map_zero, mul_zero, sub_zero, zero_add] at this
      exact (mul_eq_zero.mp this).resolve_left (unit t)
    simp only [Prod.mk_eq_zero, Submodule.coe_eq_zero] at hu hv hv' ⊢
    exact ⟨hu, hv, hv'⟩
  have dimU : finrank K (U × U × U) ≤ finrank K (LinearMap.ker W × LinearMap.ker W) :=
    LinearMap.finrank_le_finrank_of_injective hφ
  simp only [Module.finrank_prod] at dimU
  -- Rank and nullity of `W`.
  have nullity := LinearMap.finrank_range_add_finrank_ker W
  rw [Module.finrank_fintype_fun_eq_card] at nullity
  -- The range of `W` contains an injective image of `M`.
  have hinjM : Function.Injective (W ∘ₗ κ a₁) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m hm
    exact h₁ m (by rw [← hWκ]; exact hm)
  have rangeM : finrank K M ≤ finrank K (LinearMap.range W) := by
    rw [← LinearMap.finrank_range_of_inj hinjM]
    exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  omega

end QuaternionComplexity
