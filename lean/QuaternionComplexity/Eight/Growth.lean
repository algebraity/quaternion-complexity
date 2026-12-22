import QuaternionComplexity.Eight.Bands

/-! Each side has four distinct active wires. Until all four have
been reached, some gate must add a helper to a wire already reached. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset

variable {d : Decomp 8} {B : Bank d 6} {a b c e u v w h g x y p q : V} {A : S8}

theorem Band8.grow (f : Band8 h g p a b) (H : Helpers8 B h g) (t : Tight d p A)
    (S : Finset V) (ha : a ∈ S) (hb : b ∈ S) (small : S.card < 4) :
    ∃ x ∈ S, ∃ y ∉ S, Edge8 B p h x y ∨ Edge8 B p g x y := by
  by_contra hn
  have all : ∀ w ∈ B.nodes, pairing w p ≠ 0 → w ∈ S := by
    refine B.closed (fun w => pairing w p ≠ 0 → w ∈ S) (fun i he => by
      rcases f.src i he with e|e
      · rwa [show basis i = _ from e]
      rwa [show basis i = _ from e]) ?_
    intro u hu v hv w hw hm iu iv wp
    by_contra nw
    have hw' := f.mem H hw wp
    have edge {u r} (hu : u ∈ B.nodes) (iu : pairing u p ≠ 0 → u ∈ S)
        (mix : Mix u r w) (rp : pairing r p = 0) :
        u ∈ S ∧ Edge8 B p r u w := by
      have up : pairing u p ≠ 0 := fun e => wp (mix.pair e rp)
      exact ⟨iu up,f.mem H hu up,hw',up,wp,fun e => nw (e ▸ iu up),mix.swap.flip.swap⟩
    rcases H.cases hu with hu'|rfl|rfl
    · rcases H.cases hv with hv'|rfl|rfl
      · rcases B.fresh_helper rfl hu' hv' hw' hm with rfl|rfl
        · exact nw (iu wp)
        exact nw (iv wp)
      · obtain ⟨h₁,h₂⟩ := edge hu iu hm f.hp
        exact hn ⟨u,h₁,w,nw,.inl h₂⟩
      obtain ⟨h₁,h₂⟩ := edge hu iu hm f.gp
      exact hn ⟨u,h₁,w,nw,.inr h₂⟩
    · obtain ⟨h₁,h₂⟩ := edge hv iv hm.swap f.hp
      exact hn ⟨v,h₁,w,nw,.inl h₂⟩
    obtain ⟨h₁,h₂⟩ := edge hv iv hm.swap f.gp
    exact hn ⟨v,h₁,w,nw,.inr h₂⟩
  have sub : A.image B.wire ⊆ S := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    apply all _ (B.mem i)
    intro he
    obtain ⟨c,hc⟩ := B.repr i
    exact (t.active hi).1 (by rw [hc,pairing_smul_left,he,mul_zero])
  have hc := card_le_card sub
  rw [card_image_of_injective _ B.inj8,t.card] at hc
  exact small.not_ge hc

theorem Band8.first (f : Band8 h g p a b) (H : Helpers8 B h g) (t : Tight d p A)
    (mix : Mix a b h) :
    ∃ x y, (x = a ∨ x = b) ∧ y ≠ a ∧ y ≠ b ∧ Edge8 B p g x y := by
  obtain ⟨x,hx,y,hy,e⟩ := f.grow H t {a,b} (by simp) (by simp)
    ((card_insert_le _ _).trans_lt (by simp))
  rw [mem_insert,mem_singleton] at hx
  simp only [mem_insert,mem_singleton,not_or] at hy
  refine ⟨x,y,hx,hy.1,hy.2,e.resolve_left ?_⟩
  intro he
  rcases hx with rfl|rfl
  · exact hy.2 ((f.edge H mix).unique he)
  exact hy.1 ((f.edge H mix).swap.unique he)

theorem Band8.reverse (f : Band8 h g p a b) : Band8 g h p a b :=
  ⟨f.gp,f.hp,f.ap,f.bp,f.ne,f.src,f.left,f.right⟩

theorem Band8.next (f : Band8 h g p a b) (H : Helpers8 B h g) (t : Tight d p A) (u : V) :
    ∃ x y, y ≠ a ∧ y ≠ b ∧ y ≠ u ∧ (Edge8 B p h x y ∨ Edge8 B p g x y) := by
  have small : ({a,b,u} : Finset V).card < 4 := by
    have := card_insert_le a ({b,u} : Finset V)
    have := card_insert_le b ({u} : Finset V)
    rw [card_singleton] at this
    omega
  obtain ⟨x,_,y,hy,e⟩ := f.grow H t {a,b,u} (by simp) (by simp) small
  simp only [mem_insert,mem_singleton,not_or] at hy
  exact ⟨x,y,hy.1,hy.2.1,hy.2.2,e⟩

end QuaternionComplexity.H
