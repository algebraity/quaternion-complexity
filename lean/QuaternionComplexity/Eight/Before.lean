import QuaternionComplexity.Eight.Helpers

/-! Track the two helpers in gate order, allowing repeated parents.
Before the second helper, each used wire belongs to a plane generated
by a source and the first helper. Since three used wires cannot lie
in a plane, a shift away from a source is a single dyadic gate. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset

variable {d : Decomp 8} {B : Bank d 6} {u v w h g : V}

theorem Mix.same8 (x : V) : Mix x x x := by
  refine ⟨_,_,.weight .half,.weight .half,?_⟩
  rw [← add_smul]
  norm_num [Weight.act]

def Initial8 (h : V) := ∃ i j, Mix (ax i) (ax j) h

theorem initial8 (B : Bank d 6) : ∃ h g, Helpers8 B h g ∧ Initial8 h := by
  obtain ⟨h,g,H⟩ := B.helpers8
  by_contra hn
  have good {u} (hu : u ∈ B.nodes) (hi : Initial8 u) : u ∈ B.used := by
    rcases H.cases hu with hu|rfl|rfl
    · exact hu
    · exact (hn ⟨_,_,H,hi⟩).elim
    exact (hn ⟨_,_,H.swap,hi⟩).elim
  have all : ∀ x ∈ B.nodes, ∃ i, x = ax i := by
    refine B.closed (fun x => ∃ i, x = ax i) (fun i => ⟨i,rfl⟩) ?_
    rintro _ hu _ hv w hw hm ⟨i,rfl⟩ ⟨j,rfl⟩
    rcases B.fresh_helper rfl (good hu ⟨i,i,Mix.same8 _⟩) (good hv ⟨j,j,Mix.same8 _⟩)
      (good hw ⟨i,j,hm⟩) hm with e|e
    · exact ⟨i,e⟩
    exact ⟨j,e⟩
  obtain ⟨i,he⟩ := all h H.mem.1
  exact hn ⟨_,_,H,i,i,by rw [he]; exact Mix.same8 _⟩

def Shift8 (a h u : V) := u = a ∨ Mix a h u

def Before8 (B : Bank d 6) (h u : V) :=
  Ray h u ∨ ∃ i, ax i ∈ B.used ∧ Shift8 (ax i) h u

theorem Before8.step (hu : Before8 B h u) (hu' : u ∈ B.used)
    (hw : w ∈ B.used) (hm : Mix u h w) : Before8 B h w := by
  rcases hu with h|⟨i,hi,hs⟩
  · exact .inl (hm.closed h (ray _))
  right
  refine ⟨i,hi,?_⟩
  by_cases he : u = ax i
  · exact .inr (he ▸ hm)
  have hv := hs.resolve_left he
  rcases B.two_only hu' hi hw he (hm.closed (Inside.elem _ 0)
    (hv.swap.flip.closed (Inside.elem _ 0) (Inside.elem _ 1))) with rfl|rfl
  · exact hs
  exact .inl rfl

theorem Helpers8.second (H : Helpers8 B h g) (hg : ¬∃ i, ax i = g) :
    ∃ u v, Before8 B h u ∧ Before8 B h v ∧ u ∈ B.nodes ∧ v ∈ B.nodes ∧ Mix u v g := by
  have src (i) : ax i ≠ g → Before8 B h (ax i) := by
    intro ne
    rcases H.cases (show ax i ∈ B.nodes from B.pool.axes i) with hu|e|e
    · exact .inr ⟨i,hu,.inl rfl⟩
    · exact .inl (by rw [e];exact ray _)
    exact (ne e).elim
  by_contra hn
  have all : ∀ x ∈ B.nodes, x ≠ g ∧ Before8 B h x := by
    refine B.closed (fun x => x ≠ g ∧ Before8 B h x)
      (fun i => ⟨fun e => hg ⟨i,e⟩,src i (fun e => hg ⟨i,e⟩)⟩) ?_
    rintro u hu v hv w hw hm ⟨ug,pu⟩ ⟨vg,pv⟩
    have wg : w ≠ g := fun e => hn ⟨u,v,pu,pv,hu,hv,e ▸ hm⟩
    refine ⟨wg,?_⟩
    rcases H.cases hw with hw|e|e
    · rcases (H.cases hu).imp_right (fun t => t.resolve_right ug) with hu|rfl
      · rcases (H.cases hv).imp_right (fun t => t.resolve_right vg) with hv|rfl
        · rcases B.fresh_helper rfl hu hv hw hm with rfl|rfl
          · exact pu
          exact pv
        exact pu.step hu hw hm
      rcases (H.cases hv).imp_right (fun t => t.resolve_right vg) with hv|rfl
      · exact pv.step hv hw hm.swap
      exact .inl (hm.closed (ray _) (ray _))
    · exact .inl (by rw [e];exact ray _)
    exact (wg e).elim
  exact (all g H.swap.mem.1).1 rfl

end QuaternionComplexity.H
