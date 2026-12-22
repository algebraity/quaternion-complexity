import QuaternionComplexity.Rank
import QuaternionComplexity.Witness.Dot3
import QuaternionComplexity.Witness.Dot4

namespace QuaternionComplexity

variable {F : Type*} [Field F] {n p g : ℕ}

theorem Formula.dot_lower (d : Formula (dot (n := n) (F := F)) p) : n ≤ p := by
  apply d.left_lower
  intro x hx
  funext i
  simpa [dot] using congrFun (hx (axis i)) 0

/-- At every dimension the product and gate bounds hold simultaneously,
even if products are repeated, have zero factors or are left unused. -/
theorem dot_bounds [CharZero F] (h : BilinearAt (dot (F := F) (n := n)) p g) :
    n ≤ p ∧ n ≤ g + 1 := by
  obtain ⟨l,r,o,s,eg,hc⟩ := h
  have hq : ∀ x y : Vec n ℚ, s.run x y = dot x y := by
    apply s.descend hc
    intro x y k
    simp [dot, pairing]
  obtain ⟨m,q,d,_,_,_,_⟩ := s.prune hq
  have := d.dot_lower
  unfold Circuit.gates at eg
  omega

theorem front_single {A : ℕ → ℕ → Prop} {a b : ℕ} (h : A a b)
    (hl : ∀ p g, A p g → a ≤ p ∧ b ≤ g) : IsFront A [(a,b)] where
  realizes := by simpa using h
  covers := by simpa using hl
  minimal := by simp

theorem dot3_front (F : Type*) [Field F] [CharZero F] :
    IsFront (BilinearAt (dot (F := F) (n := 3))) [(3,2)] := by
  apply front_single (Witness.dot3_attains F)
  intro p g h
  have := dot_bounds h
  omega

theorem dot4_front (F : Type*) [Field F] [CharZero F] :
    IsFront (BilinearAt (dot (F := F) (n := 4))) [(4,3)] := by
  apply front_single (Witness.dot4_attains F)
  intro p g h
  have := dot_bounds h
  omega

end QuaternionComplexity
