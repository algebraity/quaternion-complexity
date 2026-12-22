import QuaternionComplexity.Eleven.Shape

/-! Joining components in a three-gate stage. The last join either
connects two independent triples or extends two triples meeting at
one node. Re-rooting a triple preserves the signed dyadic scales. -/
noncomputable section
namespace QuaternionComplexity.H

variable {n g : ℕ} {d : Decomp n} {a b c f p q r s u v w z : V} {S : Set V}

theorem Mix.two (h : Mix a b p) (hx : Trio a b p u) : Two a b u := by
  rcases hx with rfl|rfl|rfl
  · exact Inside.elem _ 0
  · exact Inside.elem _ 1
  exact h.closed (Inside.elem _ 0) (Inside.elem _ 1)

namespace Bank

variable (B : Bank d g)

theorem join_two (hn : n = 11) (h₁ : Mix a b p) (h₂ : Mix c f q)
    (hs : ∀ x ∈ S, Trio a b p x ∨ Trio c f q x) (e : Extend 1 S B.nodes) :
    Chain B.nodes := by
  obtain ⟨u,hu,v,hv,w,hm,eq⟩ := e.last
  have join {u v} (h : Mix u v w) (hu : Trio a b p u) (hv : Trio c f q v) :
      Chain B.nodes := by
    obtain ⟨a',b',h₁',e₁⟩ := h₁.focus hu
    obtain ⟨c',f',h₂',e₂⟩ := h₂.focus hv
    refine ⟨a',b',c',f',u,v,w,h₁',h₂',h,?_⟩
    rw [eq]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|hx
    · exact .inr (.inr rfl)
    exact (hs x hx).imp (e₁ x) (fun e => .inl (e₂ x e))
  have bad (hw : Two a b w ∨ Two c f w) : False := by
    apply B.no_planes hn a b c f
    intro x hx
    change x ∈ (B.nodes : Set V) at hx
    rw [eq] at hx
    rcases Set.mem_insert_iff.mp hx with rfl|hx
    · exact hw
    exact (hs _ hx).imp h₁.two h₂.two
  rcases hs _ hu with hu|hu <;> rcases hs _ hv with hv|hv
  · exact (bad (.inl (hm.closed (h₁.two hu) (h₁.two hv)))).elim
  · exact join hm hu hv
  · exact join hm.swap hv hu
  exact (bad (.inr (hm.closed (h₂.two hu) (h₂.two hv)))).elim

theorem join_tail (hn : n = 11) (hg : g ≤ 3) (h₁ : Mix a b p) (h₂ : Mix c f p)
    (hs : ∀ x ∈ S, Trio a b p x ∨ Trio c f p x ∨ x = s) (e : Extend 1 S B.nodes) :
    Chain B.nodes := by
  obtain ⟨u,hu,v,hv,w,hm,eq⟩ := e.last
  have bad (hw : Three p a c w ∨ Ray s w) : False := by
    apply B.no_split hn hg p a c s
    intro x hx
    change x ∈ (B.nodes : Set V) at hx
    rw [eq] at hx
    rcases Set.mem_insert_iff.mp hx with rfl|hx
    · exact hw
    rcases hs _ hx with h|h|rfl
    · exact .inl (h₁.inside (Inside.elem _ 1) (Inside.elem _ 0) h)
    · exact .inl (h₂.inside (Inside.elem _ 2) (Inside.elem _ 0) h)
    exact .inr (ray _)
  have join {a b c f u} (h₁ : Mix a b p) (h₂ : Mix c f p)
      (hs : ∀ x ∈ S, Trio a b p x ∨ Trio c f p x ∨ x = s)
      (h : Mix u s w) (ha : Trio a b p u) : Chain B.nodes := by
    rcases ha with rfl|rfl|rfl
    · refine ⟨c,f,w,s,p,_,_,h₂,h.flip,h₁.swap.flip,?_⟩
      rw [eq]
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl|hx
      · exact .inr (.inl (.inl rfl))
      specialize hs x hx
      unfold Trio at *
      tauto
    · refine ⟨c,f,w,s,p,_,_,h₂,h.flip,h₁.flip,?_⟩
      rw [eq]
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl|hx
      · exact .inr (.inl (.inl rfl))
      specialize hs x hx
      unfold Trio at *
      tauto
    exfalso
    apply B.no_hub hn
    refine ⟨_,_,_,_,_,_,_,h₁,h₂,h.flip,?_⟩
    rw [eq]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|hx
    · exact .inr (.inr (.inl rfl))
    exact (hs _ hx).imp_right (fun h => h.imp_right (fun e => .inr (.inl e)))
  have last {u} (h : Mix u s w) (hu : u ∈ S) : Chain B.nodes := by
    rcases hs _ hu with ha|ha|rfl
    · exact join h₁ h₂ hs h ha
    · exact join h₂ h₁ (fun x hx => by specialize hs x hx; tauto) h ha
    exact (bad (.inr (h.closed (ray _) (ray _)))).elim
  by_cases he : v = s
  · subst v; exact last hm hu
  by_cases hf : u = s
  · subst u; exact last hm.swap hv
  have in3 (x) (hx : x ∈ S) (he : x ≠ s) : Three p a c x := by
    rcases hs _ hx with h|h|h
    · exact h₁.inside (Inside.elem _ 1) (Inside.elem _ 0) h
    · exact h₂.inside (Inside.elem _ 2) (Inside.elem _ 0) h
    exact (he h).elim
  exact (bad (.inl (hm.closed (in3 u hu hf) (in3 v hv he)))).elim

end Bank
end QuaternionComplexity.H
