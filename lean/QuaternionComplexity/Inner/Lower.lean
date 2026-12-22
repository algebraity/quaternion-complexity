import QuaternionComplexity.Inner.Base
import QuaternionComplexity.Inner.Units
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Every decomposition of the inner product of `n`-tuples of quaternions has
at least `7n` terms, over every field of characteristic zero in which `-1` is
not a square.

Over an extension `K` with an element `I` satisfying `I * I = -1`, the
quaternions contain a system of `2 × 2` matrix units. After the change of
variables `ℓ ↦ (star ℓ * x).re` on the output, the inner product becomes the
action of the quaternions on `n`-tuples by right multiplication, which over
`K` is the product of a `2n × 2` matrix and a `2 × 2` matrix. The counting
argument of `units_bound` then gives `2r ≥ 3 · 2n + 2 · 4n`. The matrix units
depend on a parameter `S`, which is chosen so that the unit `E₀₀` has a
nonzero value under every output form of the decomposition. -/
namespace QuaternionComplexity
open Quaternion Module

section Units
variable {K : Type*} [Field K]

/-- The idempotent `(1 + I i + S j + I S k) / 2`. -/
def unit00 (I S : K) : ℍ[K] := ⟨1 / 2, I / 2, S / 2, I * S / 2⟩

/-- The matrix unit `E₀₁ = k - I j`. -/
def unit01 (I : K) : ℍ[K] := ⟨0, 0, -I, 1⟩

/-- The matrix unit `E₁₀`. -/
def unit10 (I S : K) : ℍ[K] := ⟨0, S / 2, -(I * (S ^ 2 + 1)) / 4, (S ^ 2 - 1) / 4⟩

variable [CharZero K] {I : K} (S : K) (hI : I * I = -1)
include hI

theorem unit00_mul_unit01 : unit00 I S * unit01 I = unit01 I := by
  ext <;> simp [unit00, unit01]
  all_goals first | ring1 | linear_combination S / 2 * hI | linear_combination -1 / 2 * hI

theorem unit10_mul_unit00 : unit10 I S * unit00 I S = unit10 I S := by
  ext <;> simp [unit00, unit10]
  all_goals first | ring1 | linear_combination -(S * (S ^ 2 + 1)) / 8 * hI |
    linear_combination (S ^ 2 + 1) / 8 * hI

theorem unit10_mul_unit01 : unit10 I S * unit01 I = 1 - unit00 I S := by
  ext <;> simp [unit00, unit01, unit10]
  all_goals first | ring1 | linear_combination -(S ^ 2 + 1) / 4 * hI

theorem unit01_mul_unit00 : unit01 I * unit00 I S = 0 := by
  ext <;> simp [unit00, unit01]
  all_goals first | ring1 | linear_combination -S / 2 * hI | linear_combination 1 / 2 * hI

theorem unit01_mul_unit10 : unit01 I * unit10 I S = unit00 I S := by
  ext <;> simp [unit00, unit01, unit10]
  all_goals first | ring1 | linear_combination -(S ^ 2 + 1) / 4 * hI

end Units

section Action
variable {K : Type*} [Field K] (n : ℕ)

/-- Right multiplication of every entry of an `n`-tuple by `ℓ`. -/
def rmul (ℓ : ℍ[K]) : (Fin n → ℍ[K]) →ₗ[K] (Fin n → ℍ[K]) where
  toFun p i := p i * ℓ
  map_add' p p' := funext fun i => add_mul (p i) (p' i) ℓ
  map_smul' c p := funext fun i => smul_mul_assoc c (p i) ℓ

variable {n}

@[simp] theorem rmul_apply (ℓ : ℍ[K]) (p : Fin n → ℍ[K]) (i : Fin n) :
    rmul n ℓ p i = p i * ℓ := rfl

theorem rmul_rmul (x y : ℍ[K]) (p : Fin n → ℍ[K]) :
    rmul n y (rmul n x p) = rmul n (x * y) p :=
  funext fun i => mul_assoc (p i) x y

theorem rmul_one (p : Fin n → ℍ[K]) : rmul n 1 p = p :=
  funext fun i => mul_one (p i)

theorem rmul_one_sub (x : ℍ[K]) (p : Fin n → ℍ[K]) : rmul n (1 - x) p = p - rmul n x p :=
  funext fun i => by simp [mul_sub]

theorem inner_rmul (ℓ : ℍ[K]) (p q : Fin n → ℍ[K]) :
    quaternionInner n (rmul n ℓ p) q = star ℓ * quaternionInner n p q := by
  simp [quaternionInner, Finset.mul_sum, mul_assoc]

variable (n) in
/-- The real part of the inner product, as a linear map to linear forms. -/
def innerDual : (Fin n → ℍ[K]) →ₗ[K] Module.Dual K (Fin n → ℍ[K]) :=
  (innerLinear K n).compr₂ (QuaternionAlgebra.reₗ (-1) 0 (-1))

@[simp] theorem innerDual_apply (x q : Fin n → ℍ[K]) :
    innerDual n x q = (quaternionInner n x q).re := rfl

/-- Testing against the four coordinate quaternions in each entry shows that
the real part of the inner product is a nondegenerate pairing. -/
theorem innerDual_injective : Function.Injective (innerDual (K := K) n) := by
  classical
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  funext i
  have key (y : ℍ[K]) : (star (x i) * y).re = 0 := by
    have := LinearMap.congr_fun hx (Pi.single i y)
    simpa [quaternionInner, Pi.single_apply] using this
  have h₀ := key 1
  have h₁ := key ⟨0, 1, 0, 0⟩
  have h₂ := key ⟨0, 0, 1, 0⟩
  have h₃ := key ⟨0, 0, 0, 1⟩
  simp at h₀ h₁ h₂ h₃
  ext <;> simp [h₀, h₁, h₂, h₃]

/-- The output form `ℓ ↦ (star ℓ * c).re`. -/
def outForm (c : ℍ[K]) : ℍ[K] →ₗ[K] K :=
  QuaternionAlgebra.reₗ (-1) 0 (-1) ∘ₗ LinearMap.mulRight K c ∘ₗ starLin K

@[simp] theorem outForm_apply (c ℓ : ℍ[K]) : outForm c ℓ = (star ℓ * c).re := rfl

end Action

section Count
variable {K : Type*} [Field K] [CharZero K]

/-- Over a field `K` with `I * I = -1`, a decomposition of the inner product
has at least `7n` terms, provided the unit `E₀₀` has a nonzero value under the
output form of every term with a nonzero output. -/
theorem seven_le_of_units {n r : ℕ} (a b : Fin r → (Fin n → ℍ[K]) →ₗ[K] K)
    (c : Fin r → ℍ[K])
    (dec : ∀ p q, quaternionInner n p q = ∑ t, (a t p * b t q) • c t)
    (I S : K) (hI : I * I = -1)
    (unit : ∀ t, c t ≠ 0 → (star (unit00 I S) * c t).re ≠ 0) : 7 * n ≤ r := by
  classical
  let ι := {t : Fin r // c t ≠ 0}
  let e₀ := unit00 I S
  let e₁ := unit10 I S
  let e₂ := unit01 I
  let U := LinearMap.ker (rmul n e₀)
  let Ψ : ℍ[K] → (Fin n → ℍ[K]) → Module.Dual K (Fin n → ℍ[K]) :=
    fun ℓ p => innerDual n (rmul n ℓ p)
  have hU (u : Fin n → ℍ[K]) (hu : u ∈ U) : rmul n e₀ u = 0 := LinearMap.mem_ker.mp hu
  have hdec (ℓ : ℍ[K]) (p : Fin n → ℍ[K]) :
      ∑ t : ι, (outForm (c t.1) ℓ * a t.1 p) • b t.1 = Ψ ℓ p := by
    refine LinearMap.ext fun q => ?_
    rw [LinearMap.sum_apply]
    change _ = (quaternionInner n (rmul n ℓ p) q).re
    rw [inner_rmul, dec, Finset.mul_sum]
    rw [show (∑ t, star ℓ * (a t p * b t q) • c t).re = ∑ t, (star ℓ * (a t p * b t q) • c t).re
      from map_sum (QuaternionAlgebra.reₗ (R := K) (-1) 0 (-1)) _ _]
    simp only [LinearMap.smul_apply, smul_eq_mul, outForm_apply, mul_smul_comm,
      QuaternionAlgebra.re_smul]
    rw [← Finset.sum_subtype (Finset.univ.filter fun t => c t ≠ 0) (p := fun t => c t ≠ 0)
      (by simp) (fun t => (star ℓ * c t).re * a t p * b t q), Finset.sum_filter_of_ne]
    · exact Finset.sum_congr rfl fun t _ => by ring
    · intro t _ ht hc
      exact ht (by simp [hc])
  have bound := units_bound (fun t : ι => outForm (c t.1)) (fun t => a t.1) (fun t => b t.1) Ψ
    hdec 1 (fun m hm => innerDual_injective (by rw [map_zero, ← hm]; simp [Ψ, rmul_one]))
    e₀ e₁ e₂ (fun t => unit t.1 t.2) U (rmul n e₁)
    (fun u hu => by simp [Ψ, hU u hu])
    (fun u hu => by
      simp only [Ψ, e₂]
      rw [← unit00_mul_unit01 S hI, ← rmul_rmul, hU u hu, map_zero, map_zero])
    (fun u _ => by
      simp only [Ψ]
      rw [rmul_rmul, unit10_mul_unit00 S hI])
    (fun u hu v hv e => by
      have e' := innerDual_injective e
      rw [rmul_rmul, unit10_mul_unit01 S hI, rmul_one_sub, hU u hu, sub_zero] at e'
      have h₀ := hU u hu
      rw [e', rmul_rmul, unit10_mul_unit00 S hI] at h₀
      rw [e', h₀])
  -- The dimension of `U` is at least half of `4n`.
  have dimU : finrank K (Fin n → ℍ[K]) ≤ 2 * finrank K U := by
    have nullity : finrank K (LinearMap.range (rmul n e₀)) + finrank K U =
        finrank K (Fin n → ℍ[K]) := LinearMap.finrank_range_add_finrank_ker _
    have hle : LinearMap.range (rmul n e₀) ≤ U.map (rmul n e₁) := by
      rintro _ ⟨x, rfl⟩
      refine ⟨rmul n e₂ x, ?_, ?_⟩
      · change rmul n e₀ (rmul n e₂ x) = 0
        rw [rmul_rmul, unit01_mul_unit00 S hI]
        exact funext fun i => mul_zero (x i)
      · rw [rmul_rmul, unit01_mul_unit10 S hI]
    have := (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)
    omega
  have dimM : finrank K (Fin n → ℍ[K]) = n * 4 := by
    simp [Module.finrank_pi_fintype, Quaternion.finrank_eq_four]
  have card : Fintype.card ι ≤ r := (Fintype.card_subtype_le _).trans (by simp)
  omega

end Count

section Choice
variable {F K : Type*} [Field F] [Field K] [Algebra F K]

open scoped Classical in
/-- The value of the parameter `S` at which the unit `E₀₀` can vanish on the
output form of `c`. -/
noncomputable def badValue (c : ℍ[F]) : F := if c.imJ = 0 then -c.imI / c.imK else -c.re / c.imJ

theorem badValue_eq {c : ℍ[F]} (hc : c ≠ 0) {s : F} (h₁ : c.re + s * c.imJ = 0)
    (h₂ : c.imI + s * c.imK = 0) : badValue c = s := by
  unfold badValue
  split_ifs with hJ
  · have hK : c.imK ≠ 0 := by
      intro hK
      apply hc
      rw [hJ, mul_zero, add_zero] at h₁
      rw [hK, mul_zero, add_zero] at h₂
      ext <;> simp [h₁, h₂, hJ, hK]
    field_simp
    linear_combination -h₂
  · field_simp
    linear_combination -h₁

/-- If `-1` is not a square in `F`, then `X + I Y = 0` with `X, Y` in `F`
forces `X = Y = 0`. -/
theorem eq_zero_of_add_I_mul (hF : ∀ x : F, x * x ≠ -1) {I : K} (hI : I * I = -1) {X Y : F}
    (h : algebraMap F K X + I * algebraMap F K Y = 0) : X = 0 ∧ Y = 0 := by
  by_cases hY : Y = 0
  · subst hY
    simp only [map_zero, mul_zero, add_zero, map_eq_zero_iff _ (algebraMap F K).injective] at h
    exact ⟨h, rfl⟩
  exfalso
  apply hF (-X / Y)
  apply (algebraMap F K).injective
  have hY' : algebraMap F K Y ≠ 0 := by simpa using hY
  have e : algebraMap F K (-X / Y) = I := by
    rw [map_div₀, map_neg, div_eq_iff hY']
    linear_combination -h
  rw [map_mul, e, hI, map_neg, map_one]

theorem unit_ne_zero [CharZero K] (hF : ∀ x : F, x * x ≠ -1) {I : K} (hI : I * I = -1)
    {c : ℍ[F]} (hc : c ≠ 0) {s : F} (hs : badValue c ≠ s) :
    (star (unit00 I (algebraMap F K s)) * quatMap K c).re ≠ 0 := by
  intro h0
  have e : (star (unit00 I (algebraMap F K s)) * quatMap K c).re =
      (algebraMap F K (c.re + s * c.imJ) + I * algebraMap F K (c.imI + s * c.imK)) / 2 := by
    simp [unit00, map_add, map_mul]
    ring
  rw [e, div_eq_zero_iff] at h0
  have h1 := h0.resolve_right two_ne_zero
  obtain ⟨h₁, h₂⟩ := eq_zero_of_add_I_mul hF hI h1
  exact hs (badValue_eq hc h₁ h₂)

end Choice

variable {F : Type*} [Field F]

/-- Over every field of characteristic zero in which `-1` is not a square,
every decomposition of the quaternionic inner product of `n`-tuples has at
least `7n` terms. -/
theorem quaternionInner_seven_le [CharZero F] (hF : ∀ x : F, x * x ≠ -1) {n r : ℕ}
    (h : HasTensorDecomposition F (quaternionInner (R := F) n) r) : 7 * n ≤ r := by
  classical
  obtain ⟨a, b, c, hdec⟩ := h
  let K := AlgebraicClosure F
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨a', b', hK⟩ := quaternionInner_baseChange (K := K) a b c hdec
  obtain ⟨I, hI⟩ : ∃ I : K, I * I = -1 := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) two_pos
    exact ⟨z, by rw [← hz, sq]⟩
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (Finset.univ.image fun t => badValue (c t))
  refine seven_le_of_units a' b' (fun t => quatMap K (c t)) hK I (algebraMap F K s) hI ?_
  intro t ht
  have hct : c t ≠ 0 := fun e => ht (by rw [e, map_zero])
  exact unit_ne_zero hF hI hct fun e => hs (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, e⟩)

end QuaternionComplexity
