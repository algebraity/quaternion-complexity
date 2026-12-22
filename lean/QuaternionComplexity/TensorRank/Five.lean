import QuaternionComplexity.Coordinates
import QuaternionComplexity.Cross.Plane
import Mathlib.Tactic.LinearCombination

/-! Over a field with `2 ≠ 0` and `u² + v² = -1`, a five-term formula computes
the dot and cross products simultaneously. Dropping the scalar output
gives the matching lower bound over any field. -/
namespace QuaternionComplexity

variable {F : Type*} [Field F] {n : ℕ}

theorem Formula.imagProduct_five_le (d : Formula (imagProduct (F := F)) n) : 5 ≤ n := by
  apply Cross.rank (F := F)
  refine ⟨d.a, d.b, fun t => im (d.c t), fun x y k => ?_⟩
  exact (d.eval x y k.succ).trans (congrFun (congrArg Prod.snd (imagProduct_split x y)) k)

/-- A nontrivial zero of the ternary sum of squares allows division by
one nonzero coordinate to write `-1` as the sum of two squares. -/
theorem pairing_anisotropic_of_not_sum_sq (h : ¬ ∃ u v : F, u ^ 2 + v ^ 2 = -1)
    (x : Vec 3 F) (hx : pairing x x = 0) : x = 0 := by
  have aux (a b c : F) (e : a ^ 2 + b ^ 2 + c ^ 2 = 0) : c = 0 := by
    by_contra hc
    apply h
    refine ⟨a / c, b / c, ?_⟩
    rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 hc)]
    linear_combination e
  simp [pairing, Fin.sum_univ_succ] at hx
  funext i
  fin_cases i
  · exact aux (x 1) (x 2) (x 0) (by linear_combination hx)
  · exact aux (x 2) (x 0) (x 1) (by linear_combination hx)
  · exact aux (x 0) (x 1) (x 2) (by linear_combination hx)

namespace Witness

/- Write p = u x₀ + v x₁, q = -v x₀ + u x₁, z = x₂. The input forms
are p - q ± z, p, q and p + q ± z. The output table is doubled to
keep the polynomial identity independent of division. -/
private def leftFive (u v : F) : Fin 5 → Vec 3 F :=
  ![![u+v, v-u, 1], ![u+v, v-u, -1], ![-v, u, 0], ![u, v, 0], ![u-v, v+u, 1]]

private def rightFive (u v : F) : Fin 5 → Vec 3 F :=
  ![![u+v, v-u, -1], ![u+v, v-u, 1], ![u, v, 0], ![-v, u, 0], ![u-v, v+u, -1]]

private def twiceOut (u v : F) : Fin 5 → Vec 4 F :=
  ![![1, -u, -v, 0], ![1, -v, u, 0], ![2, -2*(u+v), 2*(u-v), 2],
    ![2, -2*(u+v), 2*(u-v), -2], ![0, u+v, v-u, 0]]

set_option maxHeartbeats 2000000 in
private theorem twice_eval {u v : F} (h : u ^ 2 + v ^ 2 = -1)
    (x y : Vec 3 F) (k : Fin 4) :
    ∑ t, pairing (leftFive u v t) x * pairing (rightFive u v t) y * twiceOut u v t k =
      2 * imagProduct x y k := by
  fin_cases k <;>
    simp [leftFive, rightFive, twiceOut, pairing, Fin.sum_univ_succ, imagProduct, hamilton, pureQ]
  · linear_combination 2 * (x 0 * y 0 + x 1 * y 1) * h
  · linear_combination -2 * (x 1 * y 2 - x 2 * y 1) * h
  · linear_combination -2 * (x 2 * y 0 - x 0 * y 2) * h
  · linear_combination -2 * (x 0 * y 1 - x 1 * y 0) * h

/-- Five products for the full pure product when two is invertible and
`-1` is a sum of two squares in the coefficient field. -/
def imag5 [NeZero (2 : F)] (u v : F) (h : u ^ 2 + v ^ 2 = -1) :
    Formula (imagProduct (F := F)) 5 where
  a := leftFive u v
  b := rightFive u v
  c t := (2 : F)⁻¹ • twiceOut u v t
  eval x y k := by
    rw [← inv_mul_cancel_left₀ (NeZero.ne (2 : F)) (imagProduct x y k), ← twice_eval h,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]

end Witness
end QuaternionComplexity
