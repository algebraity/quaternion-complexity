import QuaternionComplexity.TensorRank
import Mathlib.FieldTheory.Finite.Basic

/-! When `-1` is not a sum of two squares in `F`, the sum of four squares is
anisotropic, so the pencil argument of `Hamilton.Ordered` applies and the
tensor rank of quaternion multiplication is eight. Such a field has
characteristic zero, because every element of a prime field is a sum of two
squares. -/
namespace QuaternionComplexity
open Quaternion

variable {F : Type*} [Field F]

/-- If `-1` is a sum of three squares, then it is a sum of two squares. When
`1 + a² ≠ 0`, the identity `(b² + c²)(1 + a²) = (b + ac)² + (c - ab)²` and
`b² + c² = -(1 + a²)` give the two squares after division by `(1 + a²)²`. -/
theorem sum_two_sq_of_sum_three_sq {a b c : F} (h : a ^ 2 + b ^ 2 + c ^ 2 = -1) :
    ∃ u v : F, u ^ 2 + v ^ 2 = -1 := by
  by_cases ha : 1 + a ^ 2 = 0
  · exact ⟨a, 0, by linear_combination ha⟩
  refine ⟨(b + a * c) / (1 + a ^ 2), (c - a * b) / (1 + a ^ 2), ?_⟩
  rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 ha)]
  linear_combination (1 + a ^ 2) * h

/-- If `-1` is not a sum of two squares, then the sum of four squares vanishes
only at zero. A nonzero coordinate of a zero would write `-1` as a sum of three
squares. -/
theorem sumSqAnisotropic_of_not_sum_sq (h : ¬ ∃ u v : F, u ^ 2 + v ^ 2 = -1) :
    SumSqAnisotropic F 4 := by
  have aux (a b c d : F) (e : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0) : d = 0 := by
    by_contra hd
    apply h
    apply sum_two_sq_of_sum_three_sq (a := a / d) (b := b / d) (c := c / d)
    rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, div_eq_iff (pow_ne_zero 2 hd)]
    linear_combination e
  intro x hx
  simp [pairing, Fin.sum_univ_succ] at hx
  funext i
  fin_cases i
  · exact aux (x 1) (x 2) (x 3) (x 0) (by linear_combination hx)
  · exact aux (x 2) (x 3) (x 0) (x 1) (by linear_combination hx)
  · exact aux (x 3) (x 0) (x 1) (x 2) (by linear_combination hx)
  · exact aux (x 0) (x 1) (x 2) (x 3) (by linear_combination hx)

/-- The sum of four squares is anisotropic exactly when `-1` is not a sum of
two squares. The vector `(1, u, v, 0)` is a zero whenever `u² + v² = -1`. -/
theorem sumSqAnisotropic_four_iff :
    SumSqAnisotropic F 4 ↔ ¬ ∃ u v : F, u ^ 2 + v ^ 2 = -1 := by
  refine ⟨fun hF ⟨u, v, e⟩ => ?_, sumSqAnisotropic_of_not_sum_sq⟩
  have h0 := congrFun (hF ![1, u, v, 0] (by
    simp [pairing, Fin.sum_univ_succ]
    linear_combination e)) 0
  simp at h0

/-- In positive characteristic `-1` is a sum of two squares of elements of the
prime field. -/
theorem charZero_of_not_sum_sq (h : ¬ ∃ u v : F, u ^ 2 + v ^ 2 = -1) : CharZero F := by
  obtain ⟨p, hp⟩ := CharP.exists F
  rcases Nat.eq_zero_or_pos p with rfl | pp
  · exact CharP.charP_to_charZero F
  have : NeZero p := ⟨pp.ne'⟩
  obtain ⟨a, b, e⟩ := CharP.sq_add_sq F p (-1)
  exact absurd ⟨a, b, by simpa using e⟩ h

/-- If the sum of four squares is anisotropic, then quaternion multiplication
has tensor rank eight. -/
theorem hamilton_tensorRank_of_anisotropic (hF : SumSqAnisotropic F 4) :
    HasTensorRank F (fun x y : ℍ[F] => x * y) 8 := by
  have := charZero_of_not_sum_sq (sumSqAnisotropic_four_iff.mp hF)
  refine ⟨hasDecomposition_eight, fun n hn => ?_⟩
  obtain ⟨d⟩ := HasDecomposition.formula (F := F) (n := n) hn
  exact hF.hamilton_rank d

/-- If `-1` is not a sum of two squares in `F`, then quaternion multiplication
over `F` has tensor rank eight. -/
theorem hamilton_tensorRank_of_not_sum_sq (h : ¬ ∃ u v : F, u ^ 2 + v ^ 2 = -1) :
    HasTensorRank F (fun x y : ℍ[F] => x * y) 8 :=
  hamilton_tensorRank_of_anisotropic (sumSqAnisotropic_of_not_sum_sq h)

end QuaternionComplexity
