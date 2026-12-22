import QuaternionComplexity.High.Align

/-! Each point product in the block has a mixed output column.
Both coordinates lie in the output pair of every row of the block. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset

theorem other_corners : ∀ i j k l, slot i l = slot k j → slot i j = slot k l := by decide

def Visible (S T : Region) (v : V) : Prop :=
  ∀ i ∈ S, ∀ k, v k ≠ 0 → ∃ j ∈ T, k = slot i j

theorem Visible.separate {S T : Region} {v : V} (hs : S.Nonempty)
    (h : Visible S T v) (k : Visible S Tᶜ v) : v = 0 := by
  obtain ⟨i,hi⟩ := hs
  funext r
  by_contra hn
  obtain ⟨j,hj,e⟩ := h i hi r hn
  obtain ⟨l,hl,f⟩ := k i hi r hn
  exact mem_compl.mp hl ((same_row i j l (e.symm.trans f)) ▸ hj)

theorem Visible.scale {S T : Region} {v : V} (h : Visible S T v) (a : ℚ) :
    Visible S T (a • v) :=
  fun i hi k hk => h i hi k (right_ne_zero_of_mul (show a * v k ≠ 0 from hk))

namespace SmallBox
variable {n : ℕ} {d : Decomp n} {S T : Region} {m t : Fin n} (h : SmallBox d S T)

theorem point (h : SmallBox d S T) (hm : m ∈ cells d S T)
    (pure : ∀ i ∈ cells d S T, i ≠ m → Pure (d.a i) ∧ Pure (d.b i))
    (ht : t ∈ cells d S T) (ne : t ≠ m) : ¬Pure (d.c t) ∧ Visible S T (d.c t) := by
  obtain ⟨u,hu,um,ut,e₃⟩ := third h.card hm ht ne.symm
  obtain ⟨i,hi,ai⟩ := address inter_subset_left ht (pure _ ht ne).1
  obtain ⟨j,hj,bj⟩ := address inter_subset_right ht (pure _ ht ne).2
  obtain ⟨k,hk,ak⟩ := address inter_subset_left hu (pure _ hu um).1
  obtain ⟨l,hl,bl⟩ := address inter_subset_right hu (pure _ hu um).2
  have ik := h.diff.1.axes ht hu ut.symm ai ak
  have jl := h.diff.2.axes ht hu ut.symm bj bl
  obtain ⟨h₁,h₂,h₃⟩ := alone d i l (t := m) (by
    intro w hw
    have := hw.in_cells hi hl
    rw [e₃] at this
    simp at this
    rcases this with rfl|rfl|rfl
    · rfl
    · exact (hw.2 (bj _ (by simpa using jl.symm))).elim
    exact (hw.1 (ak _ (by simpa using ik))).elim)
  obtain ⟨h₄,h₅,_⟩ := alone d k j (t := m) (by
    intro w hw
    have := hw.in_cells hk hj
    rw [e₃] at this
    simp at this
    rcases this with rfl|rfl|rfl
    · rfl
    · exact (hw.1 (ai _ (by simpa using ik.symm))).elim
    exact (hw.2 (bl _ (by simpa using jl))).elim)
  have cross := (mem_singleton.mp (h₃.entry h₅)).symm
  have diag := other_corners _ _ _ _ cross
  have diff : slot i j ≠ slot i l := fun he => jl (same_row _ _ _ he)
  have row (w) (hw : LiveAt d i j w) : w = m ∨ w = t := by
    have := hw.in_cells hi hj
    rw [e₃] at this
    simp at this
    rcases this with h|h|rfl
    · exact .inl h
    · exact .inr h
    exact (hw.1 (ak _ (by simpa using ik))).elim
  have live : LiveAt d i j t ∧ d.c t (slot i j) ≠ 0 := by
    obtain ⟨v,hv,hn⟩ := slot_hit d i j
    rcases row v hv with rfl|rfl
    · exact (diff (mem_singleton.mp (h₃.entry hn))).elim
    exact ⟨hv,hn⟩
  have cancel : d.c t (slot i l) ≠ 0 := by
    obtain ⟨v,hn,hv,he⟩ := cancel_slot (d := d) (i := i) (j := j) (t := m)
      ⟨h₁.1,h₄.2⟩ h₂ diff.symm
    rwa [(row v hv).resolve_left hn] at he
  refine ⟨Pure.mixed diff live.2 cancel,?_⟩
  intro r hr z hz
  have fs : S = {i,k} := (eq_of_subset_of_card_le
    (show ({i,k} : Region) ⊆ S by rw [insert_subset_iff,singleton_subset_iff]; exact ⟨hi,hk⟩) (by rw [h.left.size,card_pair ik])).symm
  have zz : z = slot i j ∨ z = slot i l := by
    by_cases e : z = slot i j
    · exact .inl e
    obtain ⟨v,hn,hv,he⟩ := cancel_slot live.1 hz e
    rw [(row v hv).resolve_right hn] at he
    exact .inr (mem_singleton.mp (h₃.entry he))
  rw [fs,mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl <;> rcases zz with hz|hz
  · exact ⟨_,hj,hz⟩
  · exact ⟨_,hl,hz⟩
  · exact ⟨_,hl,hz.trans diag⟩
  exact ⟨_,hj,hz.trans cross⟩

end SmallBox
end QuaternionComplexity.H
