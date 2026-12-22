import QuaternionComplexity.Eight.Modulo

/-! Finish the six-gate exclusion. Follow the first extra wire on each
side, and use reflection along whichever helper generated the last
wire on the side of the second helper's parents. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset

variable {d : Decomp 8} {B : Bank d 6} {a b c e u v w h g x y p q : V} {A : S8}

structure Layout8 (B : Bank d 6) (h g a b c e p q : V) (A : S8) : Prop where
  helpers : Helpers8 B h g
  halves : Halves d p q A
  L : Band8 h g p a b
  R : Band8 h g q c e
  mix : Mix c e h
  ab : pairing a b = 0
  ac : pairing a c = 0
  ae : pairing a e = 0
  bc : pairing b c = 0
  be : pairing b e = 0
  ce : pairing c e = 0

theorem Band8.one (f : Band8 h g p a b) : Red3 (pairing a a) 1 := by
  obtain ⟨i,rfl⟩ := f.left
  exact ⟨0,0,by simp⟩

namespace Layout8

variable (F : Layout8 B h g a b c e p q A)
include F

theorem swap : Layout8 B h g b a c e p q A :=
  ⟨F.helpers,F.halves,F.L.swap,F.R,F.mix,flip F.ab,F.bc,F.be,F.ac,F.ae,F.ce⟩

theorem ah : pairing a h = 0 := flip (F.mix.pair (flip F.ac) (flip F.ae))

theorem nh : h ≠ 0 := by
  intro hh
  have nc : c ≠ 0 := fun e => F.R.ap (by rw [e,zero_pairing])
  exact pairing_self_ne nc (F.mix.left (by rw [hh,zero_pairing]) (flip F.ce))

theorem no_h (he : Edge8 B p h x u) (hx : x = a ∨ x = b)
    (hf : Edge8 B p h y v) (hy : y ≠ x) (hy' : y ≠ u) : False := by
  have eq := he.reflect hf (F.R.edge F.helpers F.mix) F.halves hy hy' F.nh F.L.hp F.R.hp
  apply he.nonorthogonal F.nh eq.1
  rcases hx with rfl|rfl
  · exact F.ah
  exact F.swap.ah

theorem next (he : Edge8 B p h x u) (hx : x = a ∨ x = b) :
    ∃ y z, y ≠ a ∧ y ≠ b ∧ y ≠ u ∧ Edge8 B p g y z := by
  obtain ⟨z,y,ya,yb,yu,edge⟩ := F.L.next F.helpers F.halves.first u
  rcases edge with h'|g'
  · exact (F.no_h he hx h'.swap (hx.elim (fun h => h.symm ▸ ya) (fun h => h.symm ▸ yb)) yu).elim
  exact ⟨y,z,ya,yb,yu,g'.swap⟩

theorem plain (m : Mix a b g) : False := by
  obtain ⟨x,u,hx,_,_,edge⟩ := F.L.reverse.first F.helpers.swap F.halves.first m
  obtain ⟨y,z,ya,yb,_,g'⟩ := F.next edge hx
  obtain ⟨w,t,hw,_,_,q'⟩ := F.R.first F.helpers F.halves.second F.mix
  have ng : g ≠ 0 := fun e => pairing_self_ne
    (show a ≠ 0 from fun e => F.L.ap (by rw [e,zero_pairing]))
    (m.left (by rw [e,zero_pairing]) (flip F.ab))
  have hr := (F.L.edge F.helpers m).reflect g' q' F.halves ya yb ng F.L.gp F.R.gp
  apply q'.nonorthogonal ng hr.2
  rw [pairing_comm]
  rcases hw with rfl|rfl
  · exact m.pair F.ac F.bc
  exact m.pair F.ae F.be

theorem shifted (hu : Mix a h u) (un : u ∈ B.nodes) : Edge8 B p h a u := by
  have up : pairing u p ≠ 0 := fun e => F.L.ap (hu.left e F.L.hp)
  have ne : a ≠ u := fun e => pairing_self_ne F.nh (hu.swap.left (by rw [← e];exact F.ah) F.ah)
  exact ⟨F.L.used F.helpers,F.L.mem F.helpers un up,F.L.ap,up,ne,hu.swap.flip.swap⟩

theorem different (hu : Shift8 a h u) (hv : Shift8 b h v) : u ≠ v := by
  have ha : a ≠ 0 := fun e => F.L.ap (by rw [e,zero_pairing])
  have ua := hu.active (pairing_self_ne ha) (flip F.ah)
  have va := hv.off (flip F.ab) (flip F.ah)
  intro e
  exact ua (e.symm ▸ va)

theorem both (hu : Mix a h u) (hv : Mix b h v) (un : u ∈ B.nodes) (vn : v ∈ B.nodes) : False :=
  F.no_h (F.shifted hu un) (.inl rfl) (F.swap.shifted hv vn) F.L.ne.symm
    (F.different (.inr hu) (.inl rfl)).symm

theorem single (hu : Mix a h u) (un : u ∈ B.nodes) (m : Mix u b g) : False := by
  have edge := F.shifted hu un
  obtain ⟨y,z,_,yb,yu,g'⟩ := F.next edge (.inl rfl)
  obtain ⟨w,t,_,_,_,q'⟩ := F.R.first F.helpers F.halves.second F.mix
  have ub := hu.pair F.ab (flip F.swap.ah)
  have ng : g ≠ 0 := fun e => pairing_self_ne
    (show b ≠ 0 from fun e => F.L.bp (by rw [e,zero_pairing]))
    (m.swap.left (by rw [e,zero_pairing]) ub)
  have ug : Edge8 B p g u b :=
    ⟨edge.used',F.L.swap.used F.helpers,edge.yp,F.L.bp,F.different (.inr hu) (.inl rfl),m⟩
  have hr := ug.reflect g' q' F.halves yu yb ng F.L.gp F.R.gp
  exact ug.mod3 F.L.gp hr.1 ub
    (hu.red3 F.ah F.L.one (F.mix.red3 F.ce F.R.one F.R.swap.one)) F.L.swap.one

theorem finish (hu : Shift8 a h u) (hv : Shift8 b h v)
    (un : u ∈ B.nodes) (vn : v ∈ B.nodes) (m : Mix u v g) : False := by
  rcases hu with rfl|hu <;> rcases hv with rfl|hv
  · exact F.plain m
  · exact F.swap.single hv vn m.swap
  · exact F.single hu un m
  exact F.both hu hv un vn

end Layout8
end QuaternionComplexity.H
