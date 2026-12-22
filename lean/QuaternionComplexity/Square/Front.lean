import QuaternionComplexity.Front
import QuaternionComplexity.Square.Sign
import QuaternionComplexity.Witness.Square6
import QuaternionComplexity.Witness.Square7

namespace QuaternionComplexity

theorem square_bounds {F : Type*} [Field F] [CharZero F] {p g : ℕ}
    (h : GeneralAt (square (F := F)) p g) :
    (6 ≤ p ∧ 5 ≤ g) ∨ (7 ≤ p ∧ 4 ≤ g) := by
  obtain ⟨m,S,G,P,t,ho,hg,hp⟩ := Sq.extract h
  have := Sq.products t ho
  have := Sq.gate_lower t ho
  have := Sq.tradeoff t ho
  omega

theorem square_front (F : Type*) [Field F] [CharZero F] :
    IsFront (GeneralAt (square (F := F))) [(6,5),(7,4)] :=
  front_pair (Witness.square6_attains F) (Witness.square7_attains F)
    (by decide) (by decide) (fun _ _ => square_bounds)

end QuaternionComplexity
