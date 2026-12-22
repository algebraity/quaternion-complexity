import QuaternionComplexity.Inner.Lower

/-! Bounds on the tensor rank of the quaternionic inner product
`∑ i, star (p i) * q i` of two `n`-tuples. Over every ordered field, and in
particular over the real numbers, it has a decomposition with `8n` terms and
none with fewer than `7n`. The exact rank between these bounds is not
determined here. -/
namespace QuaternionComplexity
open Quaternion

variable {F : Type*} [Field F]

/-- In an ordered field `-1` is not a square. -/
theorem mul_self_ne_neg_one [LinearOrder F] [IsStrictOrderedRing F] (x : F) : x * x ≠ -1 :=
  fun h => absurd (h ▸ mul_self_nonneg x) (by simp)

/-- Over every ordered field, the inner product of `n`-tuples has a
decomposition with `8n` terms, and every decomposition has at least `7n`. -/
theorem quaternionInner_bounds_ordered [LinearOrder F] [IsStrictOrderedRing F] (n : ℕ) :
    HasTensorDecomposition F (quaternionInner (R := F) n) (8 * n) ∧
      ∀ r, HasTensorDecomposition F (quaternionInner (R := F) n) r → 7 * n ≤ r :=
  ⟨quaternionInner_decomposition n, fun _ h => quaternionInner_seven_le mul_self_ne_neg_one h⟩

/-- Over every ordered field, the tensor rank of the inner product of
`n`-tuples lies between `7n` and `8n`. -/
theorem quaternionInner_tensorRank_ordered [LinearOrder F] [IsStrictOrderedRing F] (n : ℕ) :
    ∃ k, HasTensorRank F (quaternionInner (R := F) n) k ∧ 7 * n ≤ k ∧ k ≤ 8 * n := by
  classical
  obtain ⟨upper, lower⟩ := quaternionInner_bounds_ordered (F := F) n
  have ex : ∃ k, HasTensorDecomposition F (quaternionInner (R := F) n) k := ⟨_, upper⟩
  refine ⟨Nat.find ex, ⟨Nat.find_spec ex, fun m hm => Nat.find_min' ex hm⟩,
    lower _ (Nat.find_spec ex), Nat.find_min' ex upper⟩

/-- Over the real numbers, the inner product of `n`-tuples of quaternions has
a decomposition with `8n` terms, and every decomposition has at least `7n`. -/
theorem quaternionInner_bounds_real (n : ℕ) :
    HasTensorDecomposition ℝ (quaternionInner (R := ℝ) n) (8 * n) ∧
      ∀ r, HasTensorDecomposition ℝ (quaternionInner (R := ℝ) n) r → 7 * n ≤ r :=
  quaternionInner_bounds_ordered n

/-- Over the real numbers, the tensor rank of the inner product of `n`-tuples
of quaternions lies between `7n` and `8n`. -/
theorem quaternionInner_tensorRank_real (n : ℕ) :
    ∃ k, HasTensorRank ℝ (quaternionInner (R := ℝ) n) k ∧ 7 * n ≤ k ∧ k ≤ 8 * n :=
  quaternionInner_tensorRank_ordered n

end QuaternionComplexity
