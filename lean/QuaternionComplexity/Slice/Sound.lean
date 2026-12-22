import QuaternionComplexity.Slice.Search

/-! Start the checked search from the unreduced tensor of slice
entries. All first factors come from the certified multiplicities.
The first requested label determines which term we normalize. -/
namespace QuaternionComplexity.Slice
open Imag R3 Finset

variable {n z m : ℕ} {f : Fin n → W}

theorem choose_first (hn : 9 ≤ n) (f : Fin n → W) (a : ℕ) :
    ∃ j : Fin n, ∀ i, label (f i) = a → label (f j) = a := by
  by_cases h : ∃ j, label (f j) = a
  · obtain ⟨j,hj⟩ := h
    exact ⟨j,fun _ _ => hj⟩
  exact ⟨⟨0,by omega⟩,fun i hi => (h ⟨i,hi⟩).elim⟩

theorem root_real (h : Shape.Realizes f) (hn : 9 ≤ n) (hu : n < 16) (z) :
    ∃ s p, Real (root (Shape.record (label ∘ f))) s univ (name ∘ f) p ∧
      Pick univ (name ∘ f) p firstOptions z := by
  obtain ⟨j,hj⟩ := choose_first hn f (z%64)
  obtain ⟨s,b,hp,hb,ha,he⟩ := arrange h j
  choose p hv hs hn' ht using fun i => encode (f i) (hb i)
  have small : (univ : Finset (Fin n)).card < 16 := by simpa
  have mt : Matches initial univ (name ∘ f) p := by
    intro x i k
    simp only [Function.comp_apply,ht,he]
    exact initial_ok x i k
  have recEq : Shape.record (label ∘ f) = bag univ (name ∘ f) := rfl
  rw [recEq]
  refine ⟨s,p,⟨small,rfl,tally_eq small (name ∘ f),mt,begin_budget hp,hv,hs⟩,?_⟩
  intro i _ hi
  refine ⟨j,mem_univ _,hj i hi,(hv j).first ?_⟩
  rcases hn' j with e|e
  · rw [e];decide
  rw [e];exact ha

def check (n m z : ℕ) := search n n (root m) firstOptions z

theorem check_sound (hn : 9 ≤ n) (hu : n < 16) (hz : check n m z) :
    ¬ Shape.Occurs n m := by
  rintro ⟨_,⟨f,h,rfl⟩,rfl⟩
  obtain ⟨s,p,hr,hp⟩ := root_real h hn hu z
  exact search_sound hn hr hp hz

def instanceAt (n : ℕ) (B : Shape.Book) (i z : ℕ) := check n (B.bag i) z

theorem unlisted (hn : 9 ≤ n) (hu : n < 16) {B : Shape.Book}
    (h : ∀ i < B.size, ∃ z, instanceAt n B i z = true) : ¬ Shape.Listed n B := by
  rintro ⟨i,hi,ha⟩
  obtain ⟨z,hz⟩ := h i hi
  exact check_sound hn hu hz ha

end QuaternionComplexity.Slice
