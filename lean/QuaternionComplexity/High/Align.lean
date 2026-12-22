import QuaternionComplexity.High.Slots

/-! A three-product block with one mixed form available on each input
must multiply the mixed forms together. If two different products used
them, two corners would force two pure output columns and a third
corner would be unreachable. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset

structure SmallBox {n : ℕ} (d : Decomp n) (S T : Region) : Prop where
  left : Band d.a S
  right : Band d.b T
  card : (cells d S T).card = 3

namespace SmallBox
variable {n : ℕ} {d : Decomp n} {S T : Region} (h : SmallBox d S T)

theorem diff (h : SmallBox d S T) :
    Different d.a (cells d S T) ∧ Different d.b (cells d S T) :=
  (rect_pair d h.left.size h.right.size).input_diff h.card

include h in
theorem align : ∃ t ∈ cells d S T, ∀ j ∈ cells d S T, j ≠ t → Pure (d.a j) ∧ Pure (d.b j) := by
  obtain ⟨s,hs,_,ha⟩ := h.left.mixed inter_subset_left h.card h.diff.1
  obtain ⟨t,ht,_,hb⟩ := h.right.mixed inter_subset_right h.card h.diff.2
  by_cases e : s = t
  · subst t
    exact ⟨s,hs,fun j hj ne => ⟨ha j hj ne,hb j hj ne⟩⟩
  obtain ⟨u,hu,us,ut,e₃⟩ := third h.card hs ht e
  obtain ⟨i,hi,ai⟩ := address inter_subset_left ht (ha _ ht (Ne.symm e))
  obtain ⟨j,hj,bj⟩ := address inter_subset_right hs (hb _ hs e)
  obtain ⟨k,hk,ak⟩ := address inter_subset_left hu (ha _ hu us)
  obtain ⟨l,hl,bl⟩ := address inter_subset_right hu (hb _ hu ut)
  have ik := h.diff.1.axes ht hu ut.symm ai ak
  have jl := h.diff.2.axes hs hu us.symm bj bl
  have cs := (alone d k j (t := s) (by
    intro v hv
    have := hv.in_cells hk hj
    rw [e₃] at this
    simp at this
    rcases this with rfl|rfl|rfl
    · rfl
    · exact (hv.1 (ai _ (by simpa using ik.symm))).elim
    exact (hv.2 (bl _ (by simpa using jl))).elim)).2.2
  have ct := (alone d i l (t := t) (by
    intro v hv
    have := hv.in_cells hi hl
    rw [e₃] at this
    simp at this
    rcases this with rfl|rfl|rfl
    · exact (hv.2 (bj _ (by simpa using jl.symm))).elim
    · rfl
    exact (hv.1 (ak _ (by simpa using ik))).elim)).2.2
  obtain ⟨v,hv,hn⟩ := slot_hit d i j
  have := hv.in_cells hi hj
  rw [e₃] at this
  simp at this
  rcases this with rfl|rfl|rfl
  · exact (ik (same_col _ _ _ (mem_singleton.mp (cs.entry hn)))).elim
  · exact (jl (same_row _ _ _ (mem_singleton.mp (ct.entry hn)))).elim
  exact (hv.1 (ak _ (by simpa using ik))).elim

end SmallBox
end QuaternionComplexity.H
