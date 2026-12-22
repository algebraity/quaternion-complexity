import QuaternionComplexity.Eight.Before

/-! Both helpers must be gates. Their four underlying source indices
are distinct. The parents of the second gate are the two other sources
up to a possible dyadic shift by the first helper. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset

variable {d : Decomp 8} {B : Bank d 6} {u v w h g x : V} {i j k l : Fin 4}

theorem fourth8 (i j k : Fin 4) : ∃ l, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  have e : (univ \ ({i,j,k} : Finset (Fin 4))).Nonempty := by
    apply card_pos.mp
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have h := card_insert_le i ({j,k} : Finset (Fin 4))
    have hh := card_insert_le j ({k} : Finset (Fin 4))
    rw [card_singleton] at hh
    omega
  simpa [Finset.Nonempty] using e

theorem Helpers8.outside (H : Helpers8 B h g) (m : Mix (ax i) (ax j) h)
    (a : k ≠ i) (b : k ≠ j) : pairing h (ax k) = 0 ∧ pairing g (ax k) ≠ 0 := by
  have he := m.pair (x := ax k) (by simp [a.symm]) (by simp [b.symm])
  exact ⟨he,H.hits k he⟩

theorem Before8.index (hu : Before8 B h u) :
    ∃ i, (Ray h u ∨ ax i ∈ B.used ∧ Shift8 (ax i) h u) ∧
      ∀ k, k ≠ i → pairing h (ax k) = 0 → pairing u (ax k) = 0 := by
  rcases hu with hh|⟨i,hi,hs⟩
  · exact ⟨0,.inl hh,fun _ _ he => hh _ (fun j => by fin_cases j;exact he)⟩
  refine ⟨i,.inr ⟨hi,hs⟩,?_⟩
  intro k ne he
  rcases hs with rfl|hm
  · simp [ne.symm]
  exact hm.pair (by simp [ne.symm]) he

structure Axes8 (i j k l : Fin 4) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  il : i ≠ l
  jk : j ≠ k
  jl : j ≠ l
  kl : k ≠ l
  all : ∀ t, t = i ∨ t = j ∨ t = k ∨ t = l

theorem axes8 (all : ∀ t, t = i ∨ t = j ∨ t = k ∨ t = l) : Axes8 i j k l := by
  constructor
  · intro h; obtain ⟨a,hi,hk,hl⟩ := fourth8 j k l; rcases all a with e|e|e|e <;> grind
  · intro h; obtain ⟨a,hj,hk,hl⟩ := fourth8 j k l; rcases all a with e|e|e|e <;> grind
  · intro h; obtain ⟨a,hj,hk,hl⟩ := fourth8 j k l; rcases all a with e|e|e|e <;> grind
  · intro h; obtain ⟨a,hi,hk,hl⟩ := fourth8 i k l; rcases all a with e|e|e|e <;> grind
  · intro h; obtain ⟨a,hi,hk,hl⟩ := fourth8 i k l; rcases all a with e|e|e|e <;> grind
  · intro h; obtain ⟨a,hi,hj,hl⟩ := fourth8 i j l; rcases all a with e|e|e|e <;> grind
  exact all

structure Parents8 (B : Bank d 6) (h g u v : V) (i j k l : Fin 4) : Prop where
  helpers : Helpers8 B h g
  axes : Axes8 i j k l
  first : Mix (ax i) (ax j) h
  second : Mix u v g
  up : Shift8 (ax k) h u
  vp : Shift8 (ax l) h v
  un : u ∈ B.nodes
  vn : v ∈ B.nodes

theorem parents8 (B : Bank d 6) : ∃ h g u v i j k l, Parents8 B h g u v i j k l := by
  obtain ⟨h,g,H,i,j,m⟩ := initial8 B
  have ng : ¬∃ t, ax t = g := by
    rintro ⟨t,ht⟩
    obtain ⟨a,hi,hj,ht'⟩ := fourth8 i j t
    exact (H.outside m hi hj).2 (by rw [← ht];simp [ht'.symm])
  obtain ⟨u,v,hu,hv,un,vn,sg⟩ := H.second ng
  obtain ⟨k,ku,uk⟩ := hu.index
  obtain ⟨l,lv,vl⟩ := hv.index
  have f : Axes8 i j k l := by
    apply axes8
    intro t
    by_contra! ne
    obtain ⟨hh,gg⟩ := H.outside m ne.1 ne.2.1
    exact gg (sg.pair (uk t ne.2.2.1 hh) (vl t ne.2.2.2 hh))
  have uu : ¬Ray h u := by
    intro he
    obtain ⟨hh,gg⟩ := H.outside m f.ik.symm f.jk.symm
    exact gg (sg.pair (he _ (fun a => by fin_cases a;exact hh)) (vl _ f.kl hh))
  have vv : ¬Ray h v := by
    intro he
    obtain ⟨hh,gg⟩ := H.outside m f.il.symm f.jl.symm
    exact gg (sg.pair (uk _ f.kl.symm hh) (he _ (fun a => by fin_cases a;exact hh)))
  exact ⟨h,g,u,v,i,j,k,l,H,f,m,sg,(ku.resolve_left uu).2,(lv.resolve_left vv).2,un,vn⟩

end QuaternionComplexity.H
