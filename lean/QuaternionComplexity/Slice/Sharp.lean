import QuaternionComplexity.Shape.Complete
import QuaternionComplexity.Slice.Nine
import QuaternionComplexity.Slice.Ten
import QuaternionComplexity.High.Fixed
import QuaternionComplexity.Witness.Mul9
import QuaternionComplexity.Witness.Mul10

/-! Sharp bounds on all three stages and on circuits with nine
or ten live product columns. -/
namespace QuaternionComplexity
namespace H

variable {n l r q : ℕ} {d : Decomp n}

theorem sharp9 (s : Stages d l r q) (hl : l ≤ r) (hr : r ≤ q) (hn : n = 9) :
    18 ≤ l+r+q := by
  have := nine_gates (d := d) s.left hn
  by_contra! h
  have eq : l = 5 := by omega
  subst l n
  exact Slice.exclude9 (Shape.cover9 s hl hr (by omega))

theorem sharp10 (s : Stages d l r q) (hl : l ≤ r) (hr : r ≤ q) (hn : n = 10) :
    15 ≤ l+r+q := by
  have := ten_gates (d := d) s.left hn
  by_contra! h
  have eq : l = 4 := by omega
  subst l n
  exact Slice.exclude10 (Shape.cover10 s hl hr (by omega))

end H

theorem hamilton_9 (F : Type*) [Field F] [CharZero F] :
    IsGateMin (BilinearLiveAt (hamilton (F := F))) 9 23 := by
  refine ⟨⟨_,_,_,Witness.mul9,Witness.mul9_live,rfl,Witness.mul9_correct⟩,?_⟩
  rintro k ⟨_,_,_,c,hl,rfl,h⟩
  obtain ⟨l,r,q,h₁,h₂,hg,d,s⟩ := H.live_budget c hl h
  have := H.sharp9 s h₁ h₂ rfl
  omega

theorem hamilton_10 (F : Type*) [Field F] [CharZero F] :
    IsGateMin (BilinearLiveAt (hamilton (F := F))) 10 21 := by
  refine ⟨⟨_,_,_,Witness.mul10,Witness.mul10_live,rfl,Witness.mul10_correct⟩,?_⟩
  rintro k ⟨_,_,_,c,hl,rfl,h⟩
  obtain ⟨l,r,q,h₁,h₂,hg,d,s⟩ := H.live_budget c hl h
  have := H.sharp10 s h₁ h₂ rfl
  omega

end QuaternionComplexity
