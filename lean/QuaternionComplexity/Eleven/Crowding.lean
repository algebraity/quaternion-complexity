import QuaternionComplexity.Eleven.Frequency

/-! A tight slice forces distinct right wires. A group of three terms
and four further pairs, each pair lying in a plane with the group,
would force eight different right wires. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset
variable {n g : ℕ} {d : Decomp n}

theorem crowding (h : Supply d.b g) (T : Finset (Fin n))
    (ht : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∃ x W, Tight d x W ∧ i ∈ W ∧ j ∈ W) :
    T.card ≤ 4+g := by
  obtain ⟨B⟩ := bank (d := cyc d) h
  refine (card_le_card_of_injOn B.wire (fun i _ => B.mem i) ?_).trans B.card
  intro i hi j hj e
  by_contra ne
  obtain ⟨x,W,t,hi,hj⟩ := ht i hi j hj ne
  obtain ⟨a,ha⟩ := B.repr i
  obtain ⟨b,hb⟩ := B.repr j
  change d.b i = a • B.wire i at ha
  change d.b j = b • B.wire j at hb
  have hn : a ≠ 0 := fun h => (t.active hi).2.1 (by rw [ha,h,zero_smul])
  apply (t.indep hi hj ne).1 (b * a⁻¹)
  rw [ha,hb,e,mul_smul,inv_smul_smul₀ hn]

theorem miss_pair {α : Type*} (P : Fin 4 → Finset α)
    (hp : ∀ i j, i ≠ j → Disjoint (P i) (P j)) (a b : α) :
    ∃ i j, i ≠ j ∧ a ∉ P i ∧ b ∉ P i ∧ a ∉ P j ∧ b ∉ P j := by
  classical
  let Q (x : α) := univ.filter (fun i => x ∈ P i)
  have bound (x) : (Q x).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra ne
    exact disjoint_left.mp (hp i j ne) (mem_filter.mp hi).2 (mem_filter.mp hj).2
  let U := univ \ (Q a ∪ Q b)
  have hu : 1 < U.card := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have := card_union_le (Q a) (Q b)
    have := bound a
    have := bound b
    omega
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hu
  have outside {i} (hi : i ∈ U) : a ∉ P i ∧ b ∉ P i := by simpa [U,Q] using hi
  exact ⟨i,j,hij,(outside hi).1,(outside hi).2,outside hj⟩

namespace Frame
variable (A : Frame d.a)

theorem four_pairs (hn : n = 11) (h : Supply d.b g) (z : Label) (P : Fin 4 → Finset Label)
    (U : Fin 4 → V) (hz : A.freq z = 3) (hp : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hoff : ∀ i, z ∉ P i) (hsize : ∀ i, ∑ j ∈ P i, A.freq j = 2)
    (hu : ∀ i, ∀ j ∈ P i, Two (row A.f z) (U i) (row A.f j)) : 4 ≤ g := by
  let S := univ \ A.atTags {z}
  have hc : S.card = 8 := by
    unfold S
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,A.count,sum_singleton,hz,hn]
  suffices S.card ≤ 4+g by omega
  apply crowding (d := d) h
  intro s hs t ht _
  obtain ⟨i,j,ne,si,ti,sj,tj⟩ := miss_pair P hp (A.tag s) (A.tag t)
  obtain ⟨x,hx,he⟩ := Flat.choose ![row A.f z,U i,U j] (by decide)
  let T := insert z (P i ∪ P j)
  refine ⟨x,univ \ A.atTags T,⟨hx,?_,?_⟩,?_,?_⟩
  · have hz' : z ∉ P i ∪ P j := by simp [hoff]
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,A.count,
      sum_insert hz',sum_union (hp i j ne),hz,hsize,hsize,hn]
    decide
  · intro k hk
    have ha : A.tag k ∈ T := by simpa using hk
    rw [A.eqn k,pairing_smul_left]
    apply mul_eq_zero_of_right
    rcases mem_insert.mp ha with heq|ha
    · rw [heq]; exact he 0
    rcases mem_union.mp ha with ha|ha
    · exact hu _ _ ha x (fun l => by fin_cases l; exact he 0; exact he 1)
    exact hu _ _ ha x (fun l => by fin_cases l; exact he 0; exact he 2)
  · simpa [S,T,si,sj] using hs
  simpa [S,T,ti,tj] using ht

end Frame
end QuaternionComplexity.H
