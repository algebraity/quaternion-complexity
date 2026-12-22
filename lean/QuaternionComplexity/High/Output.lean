import QuaternionComplexity.High.Mixed

/-! Counting the output-stage wires required by one block, or by two
adjacent blocks with disjoint output supports. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset
open scoped Classical

variable {n q : ℕ} {d : Decomp n} {S T : Region}

namespace Bank
variable (B : Bank d q)

def mixed : Finset V := B.nodes.filter (fun v => ¬Pure v)
def within (S T : Region) : Finset V := B.mixed.filter (Visible S T)

theorem mixed_card : B.mixed.card ≤ q := by
  obtain ⟨U,hU,h⟩ := B.pool.extras
  apply le_trans _ hU
  apply card_le_card
  intro v hv
  obtain ⟨hv,hn⟩ := mem_filter.mp hv
  rcases h v hv with ⟨j,rfl⟩|hu
  · exact (hn ⟨j,on_basis j⟩).elim
  exact hu

theorem within_disjoint (hs : S.Nonempty) (T : Region) :
    Disjoint (B.within S T) (B.within S Tᶜ) := by
  apply disjoint_left.mpr
  intro v h k
  obtain ⟨hm,hv⟩ := mem_filter.mp h
  exact Pure.ne (mem_filter.mp hm).2 (Visible.separate hs hv (mem_filter.mp k).2)

theorem within_card (hs : S.Nonempty) (T : Region) :
    (B.within S T).card + (B.within S Tᶜ).card ≤ q := by
  rw [← card_union_of_disjoint (B.within_disjoint hs T)]
  exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans B.mixed_card

end Bank

namespace SmallBox

theorem need (h : SmallBox d S T) (B : Bank (cyc (cyc d)) q) :
    2 ≤ (B.within S T).card := by
  obtain ⟨m,hm,hp⟩ := h.align
  let R := (cells d S T).erase m
  have hr : R.card = 2 := by unfold R; rw [card_erase_of_mem hm,h.card]
  have hd := (rect_pair d h.left.size h.right.size).output_diff h.card
  refine hr.ge.trans (card_le_card_of_injOn B.wire ?_ ?_)
  · intro i hi
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    obtain ⟨hn,hv⟩ := h.point hm hp hi hne
    obtain ⟨c,e⟩ := B.repr i
    change d.c i = c • B.wire i at e
    have hc : c ≠ 0 := fun hz => Pure.ne hn (by rw [e,hz,zero_smul])
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨B.mem i,fun h => hn (by rw [e]; exact h.mul _)⟩,?_⟩
    have := hv.scale c⁻¹
    rwa [e,inv_smul_smul₀ hc] at this
  intro i hi j hj he
  by_contra hn
  obtain ⟨c,hc⟩ := B.repr i
  obtain ⟨a,ha⟩ := B.repr j
  rw [he] at hc
  exact hd i (mem_of_mem_erase hi) j (mem_of_mem_erase hj) hn _ _ _ hc ha

theorem two (h : SmallBox d S T) (s : Supply d.c q) : 2 ≤ q := by
  obtain ⟨B⟩ := bank (d := cyc (cyc d)) s
  exact (h.need B).trans ((card_le_card (filter_subset _ _)).trans B.mixed_card)

theorem four (h : SmallBox d S T) (k : SmallBox d S Tᶜ) (s : Supply d.c q) : 4 ≤ q := by
  obtain ⟨B⟩ := bank (d := cyc (cyc d)) s
  have hs : S.Nonempty := card_pos.mp (by rw [h.left.size]; decide)
  exact (Nat.add_le_add (h.need B) (k.need B)).trans (B.within_card hs T)

theorem row (a : Band d.a S) (b : Band d.b T) (c : Band d.b Tᶜ)
    (hs : (occurs d.a S).card ≤ 6) (s : Supply d.c q) : 4 ≤ q := by
  have := b.split.cols (d := d) S
  have h₁ : 3 ≤ (cells d S T).card := (rect_pair d a.size b.size).lower
  have h₂ : 3 ≤ (cells d S Tᶜ).card := (rect_pair d a.size c.size).lower
  exact four (d := d) ⟨a,b,by omega⟩ ⟨a,c,by omega⟩ s

end SmallBox
end QuaternionComplexity.H
