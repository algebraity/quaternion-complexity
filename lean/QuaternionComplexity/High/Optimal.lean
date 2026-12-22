import QuaternionComplexity.High.Budget
import QuaternionComplexity.Witness.Mul12
import QuaternionComplexity.Witness.Mul16

/-! The minimum is over actual dyadic programs. In particular there is
no liveness assumption on the lower bound. Both total-28 witnesses are
valid over any field of characteristic zero. -/
namespace QuaternionComplexity

structure OptimalTotal (A : ℕ → ℕ → Prop) (k : ℕ) : Prop where
  lower : ∀ p g, A p g → k ≤ p + g
  attains : ∃ p g, A p g ∧ p + g = k

theorem hamilton_lower {F : Type*} [Field F] [CharZero F] {p g : ℕ}
    (h : BilinearAt (hamilton (F := F)) p g) : 28 ≤ p+g := by
  obtain ⟨n,l,r,q,hl,hr,hn,hg,d,s⟩ := H.budget h
  have := H.global_budget s hl hr
  omega

theorem hamilton_28 (F : Type*) [Field F] [CharZero F] :
    OptimalTotal (BilinearAt (hamilton (F := F))) 28 :=
  ⟨fun _ _ => hamilton_lower,12,16,Witness.mul12_attains F,rfl⟩

theorem hamilton_28_witnesses (F : Type*) [Field F] [CharZero F] :
    BilinearAt (hamilton (F := F)) 12 16 ∧ BilinearAt (hamilton (F := F)) 16 12 :=
  ⟨Witness.mul12_attains F,Witness.mul16_attains F⟩

end QuaternionComplexity
