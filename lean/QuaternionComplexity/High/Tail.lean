import QuaternionComplexity.High.Fixed
import QuaternionComplexity.High.Rewire

/-! Duplicate one product and replace its old uses by twice the
original minus the copy. Both columns stay live. -/
namespace QuaternionComplexity

variable {F : Type*} [Field F] {a b d p g : ℕ}

theorem BilinearLiveAt.more {f : Vec a F → Vec b F → Vec d F}
    (h : BilinearLiveAt f p g) (hp : 0 < p) : BilinearLiveAt f (p+1) (g+1) := by
  obtain ⟨l,r,o,c,hl,rfl,hc⟩ := h
  let i : Fin p := ⟨0,hp⟩
  refine ⟨l,r,o+1,c.duplicate i,c.duplicate_live i hl,?_,?_⟩
  · unfold Circuit.gates; omega
  intro x y
  rw [Circuit.duplicate_run,hc]

theorem hamilton_tail (F : Type*) [Field F] [CharZero F] (p : ℕ) (hp : 16 ≤ p) :
    IsGateMin (BilinearLiveAt (hamilton (F := F))) p (p-4) := by
  induction p, hp using Nat.le_induction with
  | base => exact hamilton_16 F
  | succ n hn ih =>
    constructor
    · rw [show n+1-4 = n-4+1 by omega]
      exact ih.realizes.more (by omega)
    intro k h
    have := hamilton_live_bound h
    omega

def Dominates (x y : ℕ × ℕ) :=
  x.1 ≤ y.1 ∧ x.2 ≤ y.2 ∧ (x.1 < y.1 ∨ x.2 < y.2)

theorem hamilton_dominated (F : Type*) [Field F] [CharZero F] {p g : ℕ}
    (h : BilinearLiveAt (hamilton (F := F)) p g) (hp : p = 13 ∨ p = 14) :
    BilinearLiveAt (hamilton (F := F)) 12 16 ∧ Dominates (12,16) (p,g) := by
  refine ⟨(hamilton_12 F).realizes,?_⟩
  have := hamilton_live_bound h
  simp only [Dominates]
  omega

end QuaternionComplexity
