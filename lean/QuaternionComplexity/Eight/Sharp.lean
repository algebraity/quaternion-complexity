import QuaternionComplexity.Eight.Cases
import QuaternionComplexity.High.Fixed
import QuaternionComplexity.Witness.Mul8

/-! Sharp dyadic rank-eight bound, for the loose projective supply
model in each of the three modes and for actual circuits. -/
namespace QuaternionComplexity

theorem H.Bank.no_six {d : H.Decomp 8} (B : H.Bank d 6) : False := by
  obtain ⟨h,g,u,v,i,j,k,l,m⟩ := H.parents8 B
  obtain ⟨p,q,A,L,R,T⟩ := m.bands
  have t := m.axes
  have F : H.Layout8 B h g (H.ax k) (H.ax l) (H.ax i) (H.ax j) p q A := by
    refine ⟨m.helpers,T,L,R,m.first,?_,?_,?_,?_,?_,?_⟩
    · simp [t.kl]
    · simp [t.ik.symm]
    · simp [t.jk.symm]
    · simp [t.il.symm]
    · simp [t.jl.symm]
    simp [t.ij]
  exact F.finish m.up m.vp m.un m.vn m.second

theorem H.seven_gates {d : H.Decomp 8} {g : ℕ} (h : Supply d.a g) : 7 ≤ g := by
  have := H.eight_gates (d := d) h rfl
  by_contra! hg
  have he : g = 6 := by omega
  subst g
  obtain ⟨B⟩ := H.bank (d := d) h
  exact B.no_six

theorem hamilton_eight {F : Type*} [Field F] [CharZero F] {g : ℕ}
    (h : BilinearAt (hamilton (F := F)) 8 g) : 25 ≤ g := by
  obtain ⟨n,l,r,q,hl,hr,hp,hg,d,s⟩ := H.budget h
  have := H.rank d
  have he : n = 8 := by omega
  subst n
  have := H.seven_gates (d := d) s.left
  omega

theorem hamilton_8 (F : Type*) [Field F] [CharZero F] :
    IsGateMin (BilinearLiveAt (hamilton (F := F))) 8 25 := by
  exact ⟨⟨_,_,_,Witness.mul8,Witness.mul8_live,rfl,Witness.mul8_correct⟩,
    fun _ h => hamilton_eight h.feasible⟩

end QuaternionComplexity
