import QuaternionComplexity.Eleven.Connect

noncomputable section
namespace QuaternionComplexity.H.Bank
open Finset

variable {n g : ℕ} {d : Decomp n} {a b p r s : V} {S : Set V} (B : Bank d g)

theorem second (hn : n = 11) (hg : g ≤ 3) (h₁ : Mix a b p)
    (hs : ∀ x ∈ S, Trio a b p x ∨ x = r ∨ x = s) (e : Extend 2 S B.nodes) :
    Chain B.nodes := by
  obtain ⟨u,hu,v,hv,w,hm,he⟩ := e.unfold
  have bad (hw : Two a b w ∨ Ray r w ∨ Ray s w) : False := by
    apply B.bad211 hn hg (p := a) (q := b) (r := r) (s := s) _ he
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|hx
    · exact hw
    rcases hs _ hx with h|rfl|rfl
    · exact .inl (h₁.two h)
    · exact .inr (.inl (ray _))
    exact .inr (.inr (ray _))
  have attach {r s u} (hs : ∀ x ∈ S, Trio a b p x ∨ x = r ∨ x = s)
      (h : Mix u r w) (hu : Trio a b p u) : Chain B.nodes := by
    obtain ⟨i,j,ht,hij⟩ := h₁.focus hu
    apply B.join_tail hn hg ht h.flip (s := s) _ he
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|hx
    · exact .inr (.inl (.inl rfl))
    rcases hs _ hx with h|rfl|rfl
    · exact .inl (hij x h)
    · exact .inr (.inl (.inr (.inl rfl)))
    exact .inr (.inr rfl)
  have hs' (x) (hx : x ∈ S) := (hs x hx).imp_right Or.symm
  have disjoint (h : Mix r s w) : Chain B.nodes := by
    apply B.join_two hn h₁ h _ he
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|hx
    · exact .inr (.inr (.inr rfl))
    exact (hs _ hx).imp_right (fun he => he.imp_right Or.inl)
  rcases hs _ hu with ha|rfl|rfl <;> rcases hs _ hv with hb|rfl|rfl
  · exact (bad (.inl (hm.closed (h₁.two ha) (h₁.two hb)))).elim
  · exact attach hs hm ha
  · exact attach hs' hm ha
  · exact attach hs hm.swap hb
  · exact (bad (.inr (.inl (hm.closed (ray _) (ray _))))).elim
  · exact disjoint hm
  · exact attach hs' hm.swap hb
  · exact disjoint hm.swap
  exact (bad (.inr (.inr (hm.closed (ray _) (ray _))))).elim

theorem chain (hn : n = 11) (hg : g = 3) : Chain B.nodes := by
  subst g
  obtain ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,w,h,e⟩ := B.extension.unfold
  by_cases hij : i = j
  · subst j
    exfalso
    apply B.bad1111 hn (by decide) (p := basis 0) (q := basis 1) (r := basis 2)
      (s := basis 3) _ e
    have choose (k : Fin 4) (v) (hv : Ray (basis k) v) :
        Ray (basis 0) v ∨ Ray (basis 1) v ∨ Ray (basis 2) v ∨ Ray (basis 3) v := by
      fin_cases k
      · exact .inl hv
      · exact .inr (.inl hv)
      · exact .inr (.inr (.inl hv))
      exact .inr (.inr (.inr hv))
    intro v hv
    rcases Set.mem_insert_iff.mp hv with rfl|⟨k,rfl⟩
    · exact choose i _ (h.closed (ray _) (ray _))
    exact choose k _ (ray _)
  have hcard : (univ \ ({i,j} : Finset (Fin 4))).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _),card_pair hij,card_univ,Fintype.card_fin]
  obtain ⟨k,l,_,hk⟩ := card_eq_two.mp hcard
  apply B.second hn (by decide) h (r := basis k) (s := basis l) _ e
  intro v hv
  rcases Set.mem_insert_iff.mp hv with rfl|⟨t,rfl⟩
  · exact .inl (.inr (.inr rfl))
  by_cases it : t = i
  · subst t; exact .inl (.inl rfl)
  by_cases jt : t = j
  · subst t; exact .inl (.inr (.inl rfl))
  have : t ∈ univ \ ({i,j} : Finset (Fin 4)) := by simp [it,jt]
  rw [hk,mem_insert,mem_singleton] at this
  exact .inr (this.imp (congrArg basis) (congrArg basis))

end QuaternionComplexity.H.Bank
