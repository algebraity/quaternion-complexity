import QuaternionComplexity.TensorRank.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Every bilinear algorithm for the product of two `2 × 2` matrices over a
field uses at least seven products. The proof is the substitution argument of
Bläser, Christandl and Zuiddam for the trilinear form `tr (X Y Z)`. Five terms
are removed one at a time, each by restricting one of the three arguments to
the kernel of a linear form of that term. On the remaining subspaces the form
reduces to the inner product of the first row of `X` with the first column of
`Y`, which needs two more terms. -/
namespace QuaternionComplexity
open Matrix

variable {F : Type*} [Field F] {n : ℕ}

/-- A form that is nonzero at `v` vanishes at `V - k • v` for some `k`. -/
private theorem exists_coef (f : Matrix (Fin 2) (Fin 2) F →ₗ[F] F)
    {v : Matrix (Fin 2) (Fin 2) F} (hv : f v ≠ 0) (V : Matrix (Fin 2) (Fin 2) F) :
    ∃ k : F, f (V - k • v) = 0 :=
  ⟨f V / f v, by rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, sub_self]⟩

/-- A nonzero sum has a nonzero term outside any set of vanishing terms. -/
private theorem exists_new {S : Finset (Fin n)} {f : Fin n → F}
    (hS : ∀ t ∈ S, f t = 0) (h : ∑ t, f t ≠ 0) : ∃ t ∉ S, f t ≠ 0 := by
  by_contra! hc
  exact h (Finset.sum_eq_zero fun t _ => if ht : t ∈ S then hS t ht else hc t ht)

/-- The trilinear form `tr (X Y Z)` in coordinates. -/
private theorem trace_mul_mul (X Y Z : Matrix (Fin 2) (Fin 2) F) :
    trace (X * Y * Z) =
      X 0 0 * Y 0 0 * Z 0 0 + X 0 0 * Y 0 1 * Z 1 0 + X 0 1 * Y 1 0 * Z 0 0 +
      X 0 1 * Y 1 1 * Z 1 0 + X 1 0 * Y 0 0 * Z 0 1 + X 1 0 * Y 0 1 * Z 1 1 +
      X 1 1 * Y 1 0 * Z 0 1 + X 1 1 * Y 1 1 * Z 1 1 := by
  simp only [trace_fin_two, mul_apply, Fin.sum_univ_two]
  ring

/-- The substitution argument for a decomposition in which the output of the
term `ρ₁` has first row `(0, c)` with `c ≠ 0`. -/
private theorem seven_le_of_normal (a b : Fin n → Matrix (Fin 2) (Fin 2) F →ₗ[F] F)
    (c : Fin n → Matrix (Fin 2) (Fin 2) F)
    (e : ∀ X Y, X * Y = ∑ t, (a t X * b t Y) • c t)
    (ρ₁ : Fin n) (h00 : c ρ₁ 0 0 = 0) (h01 : c ρ₁ 0 1 ≠ 0) : 7 ≤ n := by
  have tri : ∀ X Y Z, trace (X * Y * Z) = ∑ t, a t X * b t Y * trace (c t * Z) := by
    intro X Y Z
    rw [e X Y, Finset.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [smul_mul_assoc, trace_smul, smul_eq_mul]
  have step : ∀ (S : Finset (Fin n)) (X Y Z : Matrix (Fin 2) (Fin 2) F),
      (∀ t ∈ S, a t X * b t Y * trace (c t * Z) = 0) → trace (X * Y * Z) ≠ 0 →
      ∃ t ∉ S, a t X * b t Y * trace (c t * Z) ≠ 0 :=
    fun S X Y Z hS h => exists_new hS (by rwa [← tri])
  -- Restrict `Z` to the kernel of the output form of `ρ₁`.
  let w : Matrix (Fin 2) (Fin 2) F →ₗ[F] F :=
    (traceLinearMap (Fin 2) F F) ∘ₗ LinearMap.mulLeft F (c ρ₁)
  have hw : ∀ Z, w Z = trace (c ρ₁ * Z) := fun _ => rfl
  have hw10 : w !![0, 0; 1, 0] ≠ 0 := by
    simpa [hw, trace_fin_two, mul_apply, Fin.sum_univ_two] using h01
  have hw00 : trace (c ρ₁ * !![1, 0; 0, 0]) = 0 := by
    simp [trace_fin_two, mul_apply, Fin.sum_univ_two, h00]
  obtain ⟨k₀, hk₀⟩ := exists_coef w hw10 !![0, 0; 0, 1]
  obtain ⟨k₁, hk₁⟩ := exists_coef w hw10 !![0, 1; 0, 0]
  rw [hw] at hk₀ hk₁
  -- The second and third terms are removed through `Y`.
  obtain ⟨ρ₂, hρ₂, h₂⟩ := step {ρ₁} !![0, 0; 0, 1] !![0, 0; 0, 1]
    (!![0, 0; 0, 1] - k₀ • !![0, 0; 1, 0])
    (by
      intro t ht
      rw [Finset.mem_singleton] at ht
      subst ht
      rw [hk₀, mul_zero])
    (by rw [trace_mul_mul]; simp)
  have hb₂ : b ρ₂ !![0, 0; 0, 1] ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h₂)
  obtain ⟨k₂, hk₂⟩ := exists_coef (b ρ₂) hb₂ !![0, 1; 0, 0]
  obtain ⟨ρ₃, hρ₃, h₃⟩ := step {ρ₂, ρ₁} !![0, 0; 1, 0]
    (!![0, 1; 0, 0] - k₂ • !![0, 0; 0, 1]) (!![0, 0; 0, 1] - k₀ • !![0, 0; 1, 0])
    (by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · rw [hk₂, mul_zero, zero_mul]
      · rw [hk₀, mul_zero])
    (by rw [trace_mul_mul]; simp)
  have hb₃ : b ρ₃ (!![0, 1; 0, 0] - k₂ • !![0, 0; 0, 1]) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul h₃)
  have pairY : ∀ V : Matrix (Fin 2) (Fin 2) F, ∃ Y : Matrix (Fin 2) (Fin 2) F,
      b ρ₂ Y = 0 ∧ b ρ₃ Y = 0 ∧ Y 0 0 = V 0 0 ∧ Y 1 0 = V 1 0 := by
    intro V
    obtain ⟨k, hk⟩ := exists_coef (b ρ₂) hb₂ V
    obtain ⟨k', hk'⟩ := exists_coef (b ρ₃) hb₃ (V - k • !![0, 0; 0, 1])
    refine ⟨V - k • !![0, 0; 0, 1] - k' • (!![0, 1; 0, 0] - k₂ • !![0, 0; 0, 1]), ?_, hk', ?_, ?_⟩
    · rw [map_sub _ (V - k • _), map_smul, hk, hk₂, smul_zero, sub_zero]
    · simp
    · simp
  obtain ⟨Y₁, hY₁₂, hY₁₃, hY₁₀, hY₁₁⟩ := pairY !![1, 0; 0, 0]
  obtain ⟨Y₂, hY₂₂, hY₂₃, hY₂₀, hY₂₁⟩ := pairY !![0, 0; 1, 0]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one] at hY₁₀ hY₁₁ hY₂₀ hY₂₁
  -- The fourth and fifth terms are removed through `X`.
  obtain ⟨ρ₄, hρ₄, h₄⟩ := step {ρ₃, ρ₂, ρ₁} !![0, 0; 1, 0] Y₁
    (!![0, 1; 0, 0] - k₁ • !![0, 0; 1, 0])
    (by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · rw [hY₁₃, mul_zero, zero_mul]
      · rw [hY₁₂, mul_zero, zero_mul]
      · rw [hk₁, mul_zero])
    (by rw [trace_mul_mul]; simp [hY₁₀])
  have ha₄ : a ρ₄ !![0, 0; 1, 0] ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h₄)
  obtain ⟨k₄, hk₄⟩ := exists_coef (a ρ₄) ha₄ !![0, 0; 0, 1]
  obtain ⟨ρ₅, hρ₅, h₅⟩ := step {ρ₄, ρ₃, ρ₂, ρ₁} (!![0, 0; 0, 1] - k₄ • !![0, 0; 1, 0]) Y₂
    (!![0, 1; 0, 0] - k₁ • !![0, 0; 1, 0])
    (by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · rw [hk₄, zero_mul, zero_mul]
      · rw [hY₂₃, mul_zero, zero_mul]
      · rw [hY₂₂, mul_zero, zero_mul]
      · rw [hk₁, mul_zero])
    (by rw [trace_mul_mul]; simp [hY₂₀, hY₂₁])
  have ha₅ : a ρ₅ (!![0, 0; 0, 1] - k₄ • !![0, 0; 1, 0]) ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul h₅)
  have pairX : ∀ V : Matrix (Fin 2) (Fin 2) F, ∃ X : Matrix (Fin 2) (Fin 2) F,
      a ρ₄ X = 0 ∧ a ρ₅ X = 0 ∧ X 0 0 = V 0 0 ∧ X 0 1 = V 0 1 := by
    intro V
    obtain ⟨k, hk⟩ := exists_coef (a ρ₄) ha₄ V
    obtain ⟨k', hk'⟩ := exists_coef (a ρ₅) ha₅ (V - k • !![0, 0; 1, 0])
    refine ⟨V - k • !![0, 0; 1, 0] - k' • (!![0, 0; 0, 1] - k₄ • !![0, 0; 1, 0]),
      ?_, hk', ?_, ?_⟩
    · rw [map_sub _ (V - k • _), map_smul, hk, hk₄, smul_zero, sub_zero]
    · simp
    · simp
  obtain ⟨X₁, hX₁₄, hX₁₅, hX₁₀, hX₁₁⟩ := pairX !![1, 0; 0, 0]
  obtain ⟨X₂, hX₂₄, hX₂₅, hX₂₀, hX₂₁⟩ := pairX !![0, 1; 0, 0]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one] at hX₁₀ hX₁₁ hX₂₀ hX₂₁
  -- On these subspaces, with `Z = E₁₁`, the form is `x₁₁ y₁₁ + x₁₂ y₂₁`.
  obtain ⟨ρ₆, hρ₆, h₆⟩ := step {ρ₅, ρ₄, ρ₃, ρ₂, ρ₁} X₁ Y₁ !![1, 0; 0, 0]
    (by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · rw [hX₁₅, zero_mul, zero_mul]
      · rw [hX₁₄, zero_mul, zero_mul]
      · rw [hY₁₃, mul_zero, zero_mul]
      · rw [hY₁₂, mul_zero, zero_mul]
      · rw [hw00, mul_zero])
    (by rw [trace_mul_mul]; simp [hX₁₀, hX₁₁, hY₁₀, hY₁₁])
  have ha₆ : a ρ₆ X₁ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h₆)
  obtain ⟨ρ₇, hρ₇, -⟩ := step {ρ₆, ρ₅, ρ₄, ρ₃, ρ₂, ρ₁}
    (a ρ₆ X₂ • X₁ - a ρ₆ X₁ • X₂) Y₂ !![1, 0; 0, 0]
    (by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (a t X₂), sub_self,
          zero_mul, zero_mul]
      · rw [map_sub, map_smul, map_smul, hX₁₅, hX₂₅, smul_zero, smul_zero, sub_zero,
          zero_mul, zero_mul]
      · rw [map_sub, map_smul, map_smul, hX₁₄, hX₂₄, smul_zero, smul_zero, sub_zero,
          zero_mul, zero_mul]
      · rw [hY₂₃, mul_zero, zero_mul]
      · rw [hY₂₂, mul_zero, zero_mul]
      · rw [hw00, mul_zero])
    (by rw [trace_mul_mul]; simpa [hX₁₀, hX₁₁, hX₂₀, hX₂₁, hY₂₀, hY₂₁] using ha₆)
  -- The seven terms are distinct.
  have card : ({ρ₇, ρ₆, ρ₅, ρ₄, ρ₃, ρ₂, ρ₁} : Finset (Fin n)).card = 7 := by
    rw [Finset.card_insert_of_notMem hρ₇, Finset.card_insert_of_notMem hρ₆,
      Finset.card_insert_of_notMem hρ₅, Finset.card_insert_of_notMem hρ₄,
      Finset.card_insert_of_notMem hρ₃, Finset.card_insert_of_notMem hρ₂,
      Finset.card_singleton]
  simpa [card] using Finset.card_le_univ ({ρ₇, ρ₆, ρ₅, ρ₄, ρ₃, ρ₂, ρ₁} : Finset (Fin n))

/-- Every decomposition of the product of `2 × 2` matrices over a field has at
least seven terms. A change of basis `Y ↦ Y U`, `Z ↦ Z U⁻¹` first makes the
output of one term have first row `(0, 1)`. -/
theorem matrix_two_seven_le
    (h : HasTensorDecomposition F (fun X Y : Matrix (Fin 2) (Fin 2) F => X * Y) n) :
    7 ≤ n := by
  obtain ⟨a, b, c, e⟩ := h
  have e : ∀ X Y, X * Y = ∑ t, (a t X * b t Y) • c t := e
  obtain ⟨ρ, hρ⟩ : ∃ ρ, c ρ 0 0 ≠ 0 := by
    by_contra! hc
    have h1 := congrFun (congrFun (e 1 1) 0) 0
    simp [Matrix.sum_apply, hc] at h1
  let U : Matrix (Fin 2) (Fin 2) F := !![0, 1; c ρ 0 0, c ρ 0 1]
  let V : Matrix (Fin 2) (Fin 2) F := !![-(c ρ 0 1) / c ρ 0 0, 1 / c ρ 0 0; 1, 0]
  have hUV : U * V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, V, mul_apply, Fin.sum_univ_two] <;> field_simp; ring
  refine seven_le_of_normal a (fun t => b t ∘ₗ LinearMap.mulRight F U) (fun t => c t * V)
    (fun X Y => ?_) ρ ?_ ?_
  · calc X * Y = X * (Y * U) * V := by rw [mul_assoc, mul_assoc, hUV, mul_one]
      _ = _ := by
        rw [e X (Y * U), Finset.sum_mul]
        simp
  · simp [V, mul_apply, Fin.sum_univ_two]
    field_simp
    ring
  · simp [V, mul_apply, Fin.sum_univ_two, hρ]

end QuaternionComplexity
