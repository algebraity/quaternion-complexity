import QuaternionComplexity.Residue.Search

namespace QuaternionComplexity.R3
open Imag

variable {s : Scope} {z : Spot} {x y u v : W} {l : List ℕ} {k : List ℕ → Bool}

theorem skip {a b : Bool} (h : (!a || b) = true) (e : a = true) : b = true := by
  simpa [e] using h

theorem Wing.check (g : Wing s z x y) (hs : Low s) (hl : Kept s l)
    (h : wing x y (num z) l k) : ∃ t, Kept s t ∧ k t := by
  obtain ⟨p,a,b,hp,ha,hb,pa,pb,ab⟩ := g
  unfold wing at h
  have e := every_good h (bit_and.mpr ⟨hp.right.bit,hp.sep.bit⟩)
  have f := pick_good e ha pa.direct
  have r := pick_good (skip f (hs.partialFits (ha.stored (hp.kept hl)))) hb (pb.direct.both ab.cleared)
  have ht := hb.stored (ha.stored (hp.kept hl))
  refine ⟨_,ht,?_⟩
  exact skip r (hs.partialFits ht)

theorem Wing.along (g : Wing s z x y) : Along [x,y] z := by
  obtain ⟨p,a,b,hp,_⟩ := g
  exact hp.left

theorem twin_good (h : twin x y u v) : ¬ Twin x y u v := by
  rintro ⟨s,z,hs,a,b⟩
  have hx : Along [x,y,u,v] z := by
    have h₁ := a.along
    have h₂ := b.along
    simp only [Along,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
      implies_true,and_true] at h₁ h₂ ⊢
    exact ⟨h₁.1,h₁.2,h₂⟩
  unfold twin at h
  have hh := every_good h hx.bit
  unfold twinAt at hh
  obtain ⟨l,hl,e⟩ := a.check hs (by simp [Kept]) hh
  obtain ⟨t,ht,r⟩ := b.check hs hl e
  rw [hs.fits ht] at r
  contradiction

theorem star_good (h : star x y u) : ¬ Star x y u := by
  rintro ⟨s,d,a,b,c,hs,hd,ha,hb,hc,da,db,dc,ab,ac,bc⟩
  unfold star at h
  have e := pick_good h hd (contains_full _)
  unfold starAt at e
  have f := pick_good e ha da.cleared
  have m := ha.stored (hd.stored (l := []) (by simp [Kept]))
  have r := pick_good (skip f (hs.fits m)) hb (db.cleared.both ab.cleared)
  have ht := hb.stored (ha.stored (hd.stored (l := []) (by simp [Kept])))
  have rr := skip r (hs.fits ht)
  have q := pick_good rr hc ((dc.cleared.both ac.cleared).both bc.cleared)
  rw [hs.fits (hc.stored ht)] at q
  contradiction

end QuaternionComplexity.R3
