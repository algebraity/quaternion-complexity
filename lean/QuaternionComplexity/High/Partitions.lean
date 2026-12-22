import QuaternionComplexity.High.Rectangles

/-! The coordinate partitions forced by zero, one and two gates.
A repeated operand is allowed throughout. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset

variable {n g : ℕ} {a : Fin n → V} {d : Decomp n} {S T : Region} {u v : V}

def Split (a : Fin n → V) (S : Region) := ∀ t, On S (a t) ∨ On Sᶜ (a t)

theorem Split.flip (h : Split a S) : Split a Sᶜ := by
  intro t
  rw [compl_compl]
  exact (h t).symm

theorem Split.on (h : Split a S) {t} (ht : t ∈ occurs a S) : On S (a t) := by
  obtain ⟨i,hi,hne⟩ := mem_occurs.mp ht
  exact (h _).resolve_right (fun e => mem_compl.mp (e.entry hne) hi)

theorem Split.disjoint (h : Split a S) : Disjoint (occurs a S) (occurs a Sᶜ) := by
  apply disjoint_left.mpr
  intro t ht hu
  obtain ⟨i,hi,hne⟩ := mem_occurs.mp hu
  exact mem_compl.mp hi ((h.on ht).entry hne)

theorem Pure.split (h : Pure v) (S : Region) : On S v ∨ On Sᶜ v := by
  obtain ⟨i,hi⟩ := h
  by_cases he : i ∈ S
  · exact .inl (hi.mono (singleton_subset_iff.mpr he))
  exact .inr (hi.mono (singleton_subset_iff.mpr (mem_compl.mpr he)))

theorem two_compl (h : S.card = 2) : Sᶜ.card = 2 := by
  rw [card_compl,Fintype.card_fin,h]

/-- On this pair of coordinates there is at most one non-axis direction. -/
structure Band (a : Fin n → V) (S : Region) : Prop where
  size : S.card = 2
  split : Split a S
  single : ∃ w, ∀ i ∈ occurs a S, Pure (a i) ∨ ∃ c : ℚ, a i = c • w

structure Thin (a : Fin n → V) (S : Region) : Prop extends Band a S where
  outside : ∀ i ∈ occurs a Sᶜ, Pure (a i)

theorem Band.build (hs : S.card = 2) (hu : On S u) (hv : On Sᶜ v)
    (h : ∀ i, Pure (a i) ∨ (∃ c : ℚ, a i = c • u) ∨ ∃ c : ℚ, a i = c • v) :
    Band a S := by
  refine ⟨hs,?_,u,?_⟩
  · intro t
    rcases h t with h|⟨c,h⟩|⟨c,h⟩
    · exact h.split S
    · exact .inl (by rw [h]; exact hu.mul c)
    exact .inr (by rw [h]; exact hv.mul c)
  intro i hi
  rcases h i with h|h|⟨c,h⟩
  · exact .inl h
  · exact .inr h
  obtain ⟨j,hj,hn⟩ := mem_occurs.mp hi
  exact False.elim (hn (by rw [h]; exact hv.mul c j (by simpa)))

theorem pair_cover (i j : Fin 4) : ∃ S : Region, S.card = 2 ∧ i ∈ S ∧ j ∈ S := by
  have h : (insert i ({j} : Region)).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  obtain ⟨S,hs,_,hc⟩ := exists_subsuperset_card_eq (subset_univ _) h (by simp)
  exact ⟨S,hc,hs (by simp),hs (by simp)⟩

namespace Bank
variable (B : Bank d g)

include B in
theorem zero (hg : g = 0) : ∀ i, Pure (d.a i) := by
  subst g
  intro i
  obtain ⟨c,hc⟩ := B.repr i
  have hm : B.wire i ∈ (B.nodes : Set V) := B.mem i
  rw [B.extension.zero] at hm
  obtain ⟨j,hj⟩ := hm
  rw [hc,← hj]
  exact ⟨j,(on_basis _).mul c⟩

theorem slender {w : V} (hs : S.card = 2) (hw : On S w)
    (he : (B.nodes : Set V) = insert w (Set.range basis)) : Thin d.a S := by
  have all (i) : Pure (d.a i) ∨ ∃ c : ℚ, d.a i = c • w := by
    obtain ⟨c,hc⟩ := B.repr i
    have hm : B.wire i ∈ (B.nodes : Set V) := B.mem i
    rw [he] at hm
    rcases Set.mem_insert_iff.mp hm with h|⟨j,hj⟩
    · exact .inr ⟨c,by rw [hc,h]⟩
    exact .inl ⟨j,by rw [hc,← hj]; exact (on_basis j).mul c⟩
  refine ⟨Band.build hs hw (v := 0) (fun _ _ => rfl)
    (fun i => (all i).imp_right Or.inl),?_⟩
  intro i hi
  rcases all i with h|⟨c,hc⟩
  · exact h
  obtain ⟨j,hj,hne⟩ := mem_occurs.mp hi
  exact (hne (by rw [hc]; exact hw.mul c j (mem_compl.mp hj))).elim

include B in
theorem one_partition (hg : g = 1) : ∃ S, Thin d.a S := by
  subst g
  obtain ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,w,h,e⟩ := B.extension.last
  obtain ⟨S,hs,hi,hj⟩ := pair_cover i j
  exact ⟨S,B.slender hs ((on_axis hi).mix (on_axis hj) h) e⟩

theorem two_partition' {w z : V} (hs : S.card = 2) (hw : On S w) (hz : On Sᶜ z)
    (he : (B.nodes : Set V) = insert z (insert w (Set.range basis))) :
    Band d.a S ∧ Band d.a Sᶜ := by
  have all (i) : Pure (d.a i) ∨ (∃ c : ℚ, d.a i = c • w) ∨ ∃ c : ℚ, d.a i = c • z := by
    obtain ⟨c,hc⟩ := B.repr i
    have hm : B.wire i ∈ (B.nodes : Set V) := B.mem i
    rw [he] at hm
    rcases Set.mem_insert_iff.mp hm with h|hm
    · exact .inr (.inr ⟨c,by rw [hc,h]⟩)
    rcases Set.mem_insert_iff.mp hm with h|⟨j,hj⟩
    · exact .inr (.inl ⟨c,by rw [hc,h]⟩)
    exact .inl ⟨j,by rw [hc,← hj]; exact (on_basis j).mul c⟩
  exact ⟨Band.build hs hw hz all,Band.build (two_compl hs) hz (by rwa [compl_compl])
    (fun i => (all i).imp_right Or.symm)⟩

include B in
theorem two_partition (hg : g = 2) :
    (∃ S : Region, S.card = 3 ∧ Split d.a S) ∨ (∃ S, Band d.a S ∧ Band d.a Sᶜ) := by
  subst g
  obtain ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,w,h,e⟩ := B.extension.unfold
  obtain ⟨S,hs,hi,hj⟩ := pair_cover i j
  have hw : On S w := (on_axis hi).mix (on_axis hj) h
  obtain ⟨a,ha,b,hb,z,hm,he⟩ := e.last
  have localize (u) (hu : u ∈ insert w (Set.range (basis (D := 4)))) :
      On S u ∨ ∃ k ∈ Sᶜ, u = basis k := by
    rcases Set.mem_insert_iff.mp hu with rfl|⟨k,rfl⟩
    · exact .inl hw
    by_cases hk : k ∈ S
    · exact .inl (on_axis hk)
    exact .inr ⟨_,mem_compl.mpr hk,rfl⟩
  have grow {u v} (hu : On S u) (hv : v ∈ insert w (Set.range basis)) (hm : Mix u v z) :
      ∃ T : Region, T.card = 3 ∧ Split d.a T := by
    have hk : ∃ k ∈ Sᶜ, On (insert k S) v := by
      rcases localize _ hv with h|⟨k,hk,rfl⟩
      · obtain ⟨k,hk⟩ := card_pos.mp (show 0 < Sᶜ.card by rw [two_compl hs]; decide)
        exact ⟨k,hk,h.mono (subset_insert _ _)⟩
      exact ⟨k,hk,on_axis (mem_insert_self _ _)⟩
    obtain ⟨k,hk,hv⟩ := hk
    refine ⟨insert k S,by rw [card_insert_of_notMem (mem_compl.mp hk),hs],?_⟩
    intro t
    obtain ⟨c,hc⟩ := B.repr t
    have hh : B.wire t ∈ (B.nodes : Set V) := B.mem t
    rw [he] at hh
    rw [hc]
    rcases Set.mem_insert_iff.mp hh with h|hh
    · rw [h]
      exact .inl (((hu.mono (subset_insert _ _)).mix hv hm).mul c)
    rcases Set.mem_insert_iff.mp hh with h|⟨l,h⟩
    · rw [h]
      exact .inl ((hw.mono (subset_insert _ _)).mul c)
    rw [← h]
    exact Pure.split ⟨l,(on_basis _).mul _⟩ _
  rcases localize _ ha with h|⟨k,hk,rfl⟩
  · exact .inl (grow h hb hm)
  rcases localize _ hb with h|⟨l,hl,rfl⟩
  · exact .inl (grow h ha hm.swap)
  exact .inr ⟨S,B.two_partition' hs hw ((on_axis hk).mix (on_axis hl) hm) he⟩

end Bank
end QuaternionComplexity.H
