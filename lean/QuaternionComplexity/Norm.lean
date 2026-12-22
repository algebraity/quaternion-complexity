import QuaternionComplexity.Cone
import QuaternionComplexity.Dot
import QuaternionComplexity.Witness.Norm4
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat

namespace QuaternionComplexity
open MvPolynomial Finset
noncomputable section
variable {n p g : ℕ} {F : Type*} [Field F] [CharZero F]

theorem pairing_self_zero (x : Vec n ℚ) (h : pairing x x = 0) : x = 0 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (f := fun i => x i * x i) (s := univ) (fun i _ => mul_self_nonneg _)).mp h
  funext i
  simpa using hz i (mem_univ i)

def normPoly (n : ℕ) : Pol n := ∑ i, X i * X i

theorem quad_normPoly (x : Vec n ℚ) : quad (normPoly n) x = pairing x x := by
  unfold normPoly pairing
  generalize (univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp [quad,part]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,quad_add,quad_XX,Pi.add_apply,ih]

theorem norm_bounds (h : GeneralAt (fun x : Vec n F => dot x x) p g) :
    n ≤ p ∧ n ≤ g + 1 := by
  obtain ⟨S,t,ho⟩ := h.trace (fun _ => normPoly n) (by intro x i; simp [normPoly,dot,pairing])
  obtain ⟨m,G,P,l,hg,hp⟩ := t.ledger (fun w => quad w = 0)
  have hb := l.definite (LinearMap.id : Vec n ℚ →ₗ[ℚ] Vec n ℚ)
    (fun w hw x => congrFun hw x) (ho 0)
    (fun x h => pairing_self_zero x (by simpa [quad_normPoly] using h))
  omega

theorem normSq_front (F : Type*) [Field F] [CharZero F] :
    IsFront (GeneralAt (normSq (F := F))) [(4,3)] := by
  apply front_single (Witness.norm4_attains F)
  intro p g h
  have := norm_bounds (F := F) (n := 4) h
  omega

end
end QuaternionComplexity
