import QuaternionComplexity.Residue.Force
import QuaternionComplexity.High.Fixed
import QuaternionComplexity.Witness.Mul11

/-! Sharp eleven-product bound on the three stages and on circuits
with eleven live product columns. -/
namespace QuaternionComplexity
namespace H

variable {n l r q : ℕ} {d : Decomp n}

theorem no_335 (hn : n = 11) (s : Stages d 3 3 q) (hq : q ≤ 5) : False := by
  obtain ⟨A,hA⟩ := frame_sources (d := d) s.left hn
  obtain ⟨u,ru,hu⟩ := R3.sources A hA
  obtain ⟨t,hb,hc,⟨e⟩⟩ := R3.bundle s
  exact hu (R3.forceA e ru (R3.onlyA A hn s.right) (.inl ⟨hb,hc.raise hq⟩))

theorem no_344 (hn : n = 11) (s : Stages d 3 r q) (hr : r ≤ 4) (hq : q ≤ 4) : False := by
  obtain ⟨A,hA⟩ := frame_sources (d := d) s.left hn
  obtain ⟨u,ru,hu⟩ := R3.sources A hA
  obtain ⟨t,hb,hc,⟨e⟩⟩ := R3.bundle s
  exact hu (R3.force e ru (R3.cases A hn) ⟨hb.raise hr,hc.raise hq⟩)

theorem sharp11 (s : Stages d l r q) (hl : l ≤ r) (hr : r ≤ q) (hn : n = 11) :
    12 ≤ l+r+q := by
  have := eleven_gates (d := d) s.left hn
  by_contra! h
  have h₁ : l = 3 := by omega
  subst l
  by_cases e : r = 3
  · subst r;exact no_335 hn s (by omega)
  exact no_344 hn s (by omega) (by omega)

end H

theorem hamilton_11 (F : Type*) [Field F] [CharZero F] :
    IsGateMin (BilinearLiveAt (hamilton (F := F))) 11 19 := by
  refine ⟨⟨_,_,_,Witness.mul11,Witness.mul11_live,rfl,Witness.mul11_correct⟩,?_⟩
  rintro k ⟨_,_,_,c,hl,rfl,h⟩
  obtain ⟨l,r,q,h₁,h₂,hg,d,s⟩ := H.live_budget c hl h
  have := H.sharp11 s h₁ h₂ rfl
  omega

end QuaternionComplexity
