import QuaternionComplexity.High.Optimal
import QuaternionComplexity.Witness.Mul13
import QuaternionComplexity.Witness.Mul14
import QuaternionComplexity.Witness.Mul15

/-! Fixed-product minima count live columns, even when two products
compute the same value. Pareto budgets also allow dead columns. -/
namespace QuaternionComplexity

variable {F : Type*} [Field F] {a b d p g : ℕ}

def BilinearLiveAt (f : Vec a F → Vec b F → Vec d F) (p g : ℕ) : Prop :=
  ∃ l r o, ∃ c : Circuit a b d l r p o, c.live ∧ c.gates = g ∧ ∀ x y, c.run x y = f x y

theorem BilinearLiveAt.feasible {f : Vec a F → Vec b F → Vec d F} (h : BilinearLiveAt f p g) :
    BilinearAt f p g := by
  obtain ⟨l,r,o,c,_,he,hc⟩ := h
  exact ⟨l,r,o,c,he,hc⟩

structure IsGateMin (A : ℕ → ℕ → Prop) (p g : ℕ) : Prop where
  realizes : A p g
  least : ∀ k, A p k → g ≤ k

variable [CharZero F]

theorem hamilton_live_bound (h : BilinearLiveAt (hamilton (F := F)) p g) :
    p ≤ g + 4 ∧ (p ≤ 13 → p + 4 ≤ g) ∧ (p ≤ 14 → p + 2 ≤ g) ∧ (p ≤ 15 → p ≤ g) := by
  obtain ⟨_,_,_,c,hl,rfl,h⟩ := h
  obtain ⟨l,r,q,h₁,h₂,hg,d,s⟩ := H.live_budget c hl h
  have := H.high_bounds s h₁ h₂
  omega

theorem hamilton_12 (F : Type*) [Field F] [CharZero F] :
    IsGateMin (BilinearLiveAt (hamilton (F := F))) 12 16 := by
  refine ⟨⟨_,_,_,Witness.mul12,Witness.mul12_live,rfl,Witness.mul12_correct⟩,?_⟩
  intro k h
  have := hamilton_live_bound h
  omega

theorem hamilton_13 (F : Type*) [Field F] [CharZero F] :
    IsGateMin (BilinearLiveAt (hamilton (F := F))) 13 17 := by
  refine ⟨⟨_,_,_,Witness.mul13,Witness.mul13_live,rfl,Witness.mul13_correct⟩,?_⟩
  intro k h
  have := hamilton_live_bound h
  omega

theorem hamilton_14 (F : Type*) [Field F] [CharZero F] :
    IsGateMin (BilinearLiveAt (hamilton (F := F))) 14 16 := by
  refine ⟨⟨_,_,_,Witness.mul14,Witness.mul14_live,rfl,Witness.mul14_correct⟩,?_⟩
  intro k h
  have := hamilton_live_bound h
  omega

theorem hamilton_15 (F : Type*) [Field F] [CharZero F] :
    IsGateMin (BilinearLiveAt (hamilton (F := F))) 15 15 := by
  refine ⟨⟨_,_,_,Witness.mul15,Witness.mul15_live,rfl,Witness.mul15_correct⟩,?_⟩
  intro k h
  have := hamilton_live_bound h
  omega

theorem hamilton_16 (F : Type*) [Field F] [CharZero F] :
    IsGateMin (BilinearLiveAt (hamilton (F := F))) 16 12 := by
  refine ⟨⟨_,_,_,Witness.mul16,Witness.mul16_live,rfl,Witness.mul16_correct⟩,?_⟩
  intro k h
  have := hamilton_live_bound h
  omega

theorem hamilton_high_cover (h : BilinearAt (hamilton (F := F)) p g) (hp : 12 ≤ p) :
    (12 ≤ p ∧ 16 ≤ g) ∨ (15 ≤ p ∧ 15 ≤ g) ∨ (16 ≤ p ∧ 12 ≤ g) := by
  obtain ⟨n,l,r,q,hl,hr,hn,hg,d,s⟩ := H.budget h
  have := H.global_budget s hl hr
  have := H.high_bounds s hl hr
  omega

theorem hamilton_high_front (F : Type*) [Field F] [CharZero F] :
    IsFront (fun p g => 12 ≤ p ∧ BilinearAt (hamilton (F := F)) p g)
      [(12,16),(15,15),(16,12)] where
  realizes := by
    simp [Witness.mul12_attains F,Witness.mul15_attains F,Witness.mul16_attains F]
  covers := by
    intro p g h
    simpa using hamilton_high_cover h.2 h.1
  minimal := by simp

end QuaternionComplexity
