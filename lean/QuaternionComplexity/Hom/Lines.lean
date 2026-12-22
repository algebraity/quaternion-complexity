import QuaternionComplexity.Imag.Paths44

/-! A reduced linear computation. Charge only gates producing a
previously unavailable direction. Zero is always available. -/
namespace QuaternionComplexity.Hom
open Imag Finset

def axes : Finset ℕ := {0,1,3,9,27}

theorem axis_in (i : Fin 4) : label (axis i) ∈ axes :=
  (show ∀ j : Fin 4, label (axis j) ∈ axes by decide +kernel) i

inductive Built : Finset ℕ → Prop where
  | base : Built axes
  | add {S : Finset ℕ} (x y : W) : Built S → label x ∈ S → label y ∈ S →
      label (x+y) ∉ S → Built (insert (label (x+y)) S)

variable {A B : Finset ℕ} {x y : W} {a b : K} {n : ℕ}

theorem Built.insert_sum (h : Built A) (hx : label x ∈ A) (hy : label y ∈ A) :
    Built (insert (label (x+y)) A) := by
  by_cases t : label (x+y) ∈ A
  · rwa [insert_eq_of_mem t]
  exact h.add x y hx hy t

theorem Built.axes_sub (h : Built A) : axes ⊆ A := by
  induction h with
  | base => exact Subset.rfl
  | add _ _ _ _ _ _ ih => exact ih.trans (subset_insert ..)

theorem Built.bounded (h : Built A) : ∀ i ∈ A, i ≤ 40 := by
  induction h with
  | base => decide
  | add x y _ _ _ _ ih =>
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact (canonical (.inr rfl) (x+y)).1
    exact ih i hi

private def Rep (U : Set (Vec 4 ℚ)) (k : ℕ) :=
  ∃ z ∈ U, ∃ w : W, Reduce z w ∧ label w = k

private theorem Rep.lift {U} (h : Rep U (label x)) : ∃ z, Ready U z ∧ Reduce z x := by
  obtain ⟨z,hz,w,hw,he⟩ := h
  obtain ⟨a,ha,ea⟩ := same_label (.inr rfl) he.symm
  rcases (show ∀ a : K, a ≠ 0 → a = 1 ∨ a = -1 by decide) a ha with rfl|rfl
  · rw [one_smul] at ea
    exact ⟨_,.of_mem hz,ea.symm ▸ hw⟩
  rw [neg_one_smul] at ea
  have s : Scale (-1) := .weight .neg
  refine ⟨_,(Ready.of_mem hz).scale s,?_⟩
  simpa only [ea,neg_one_smul] using Reduce.scale Mod3.one.neg hw

/-- Lifting a finite computation lets us reuse the previously checked
catalogs of all small stages. -/
private theorem Built.lift (h : Built A) :
    ∃ n U, Pool n U ∧ n + 5 = A.card ∧ ∀ i ∈ A, i ≠ 0 → Rep U i := by
  induction h with
  | base =>
    refine ⟨_,_,.start,by decide,?_⟩
    have e (j : Fin 4) : Rep (Set.range basis) (3^j.val) :=
      ⟨basis j,⟨j,rfl⟩,_,Reduce.axis j,axis_label (.inr rfl) j⟩
    intro i hi hn
    simp [axes] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · contradiction
    · exact e 0
    · exact e 1
    · exact e 2
    exact e 3
  | @add S u v _ hu hv fresh ih =>
    obtain ⟨n,U,p,hc,r⟩ := ih
    have nu : label u ≠ 0 := by
      intro e
      rw [(zero_label (.inr rfl) u).mp e,zero_add] at fresh
      contradiction
    have nv : label v ≠ 0 := by
      intro e
      rw [(zero_label (.inr rfl) v).mp e,add_zero] at fresh
      contradiction
    obtain ⟨x,hx,rx⟩ := (r _ hu nu).lift
    obtain ⟨y,hy,ry⟩ := (r _ hv nv).lift
    refine ⟨_,_,p.gate hx hy,by rw [card_insert_of_notMem fresh];omega,?_⟩
    intro i hi hn
    rcases mem_insert.mp hi with rfl|hi
    · exact ⟨_,Set.mem_insert _ _,_,rx.add ry,rfl⟩
    obtain ⟨z,hz,t⟩ := r i hi hn
    exact ⟨z,Set.mem_insert_of_mem _ hz,t⟩

theorem Built.cover {C : Catalog} (h : Built A) (hc : C.covers 4 n) (hz : C.col 0 = C.all)
    (hn : A.card ≤ n+5) : ∃ i < C.size, ∀ a ∈ A, Bit (C.col a) i := by
  obtain ⟨k,U,p,hk,r⟩ := h.lift
  obtain ⟨i,hi,H⟩ := hc k (by omega) U p
  refine ⟨i,hi,fun a ha => ?_⟩
  by_cases e : a = 0
  · rw [e,hz,Catalog.all]
    exact bit_range.mpr hi
  obtain ⟨z,hz,w,hw,rfl⟩ := r a ha e
  obtain ⟨u,hu,hm⟩ := H _ hz
  rwa [hw.unique hu]

end QuaternionComplexity.Hom
