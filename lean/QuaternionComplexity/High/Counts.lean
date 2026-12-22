import QuaternionComplexity.High.Partitions

noncomputable section
namespace QuaternionComplexity.H
open Finset

variable {n : ℕ} {a : Fin n → V} {S T : Region} {d : Decomp n}

theorem sum_disjoint {P Q R : Finset (Fin n)} (h : Disjoint P Q) (hp : P ⊆ R) (hq : Q ⊆ R) :
    P.card + Q.card ≤ R.card := by
  rw [← card_union_of_disjoint h]
  exact card_le_card (union_subset hp hq)

theorem Split.count (h : Split a S) : (occurs a S).card + (occurs a Sᶜ).card ≤ n := by
  have := card_le_univ (occurs a S ∪ occurs a Sᶜ)
  rwa [card_union_of_disjoint h.disjoint,Fintype.card_fin] at this

theorem Split.cols (h : Split d.b T) (S : Region) :
    (cells d S T).card + (cells d S Tᶜ).card ≤ (occurs d.a S).card :=
  sum_disjoint (h.disjoint.mono inter_subset_right inter_subset_right)
    inter_subset_left inter_subset_left

theorem Pure.disjoint_of_pair (hs : S.card = 2) (hp : ∀ i ∈ occurs a S, Pure (a i)) :
    ∃ j k : Fin 4, Disjoint (occurs a {j}) (occurs a {k}) ∧
      occurs a {j} ⊆ occurs a S ∧ occurs a {k} ⊆ occurs a S := by
  obtain ⟨j,k,ne,rfl⟩ := card_eq_two.mp hs
  have a₁ : occurs a {j} ⊆ occurs a {j,k} :=
    fun _ h => mem_occurs.mpr ⟨j,by simp,singleton_occurs.mp h⟩
  have a₂ : occurs a {k} ⊆ occurs a {j,k} :=
    fun _ h => mem_occurs.mpr ⟨k,by simp,singleton_occurs.mp h⟩
  exact ⟨j,k,disjoint_left.mpr (fun _ h f => Pure.mixed ne
    (singleton_occurs.mp h) (singleton_occurs.mp f) (hp _ (a₁ h))),a₁,a₂⟩

theorem pure_eight (hs : S.card = 2) (hp : ∀ i ∈ occurs d.a S, Pure (d.a i)) :
    8 ≤ (occurs d.a S).card := by
  obtain ⟨i,j,h,hi,hj⟩ := Pure.disjoint_of_pair hs hp
  exact (Nat.add_le_add (strip_one d i) (strip_one d j)).trans (sum_disjoint h hi hj)

theorem zero_rank (h : Supply d.a 0) : 16 ≤ n := by
  obtain ⟨B⟩ := bank (d := d) h
  have hp := B.zero rfl
  let S : Region := {0,1}
  have hs : S.card = 2 := by decide
  have sp : Split d.a S := fun i => (hp i).split S
  exact (Nat.add_le_add (pure_eight (d := d) hs (fun i _ => hp i))
    (pure_eight (d := d) (two_compl hs) (fun i _ => hp i))).trans sp.count

theorem Thin.strip_bound (h : Thin d.a S) : (occurs d.a S).card + 8 ≤ n :=
  (Nat.add_le_add_left (pure_eight (d := d) (two_compl h.size) h.outside) _).trans h.split.count

theorem one_rank (h : Supply d.a 1) : 14 ≤ n := by
  obtain ⟨B⟩ := bank (d := d) h
  obtain ⟨S,hs⟩ := B.one_partition rfl
  exact (Nat.add_le_add_right (strip_two d hs.size) 8).trans (Thin.strip_bound (d := d) hs)

theorem Thin.cols (h : Thin d.b T) (hs : S.card = 2) :
    (cells d S T).card + 4 ≤ (occurs d.a S).card := by
  obtain ⟨i,j,hd,hi,hj⟩ := Pure.disjoint_of_pair (two_compl h.size) h.outside
  have h₁ : 2 ≤ (cells d S {i}).card := hs.ge.trans (rect_lower' d S (by simp))
  have h₂ : 2 ≤ (cells d S {j}).card := hs.ge.trans (rect_lower' d S (by simp))
  have h₃ : (cells d S {i}).card + (cells d S {j}).card ≤ (cells d S Tᶜ).card :=
    sum_disjoint (hd.mono inter_subset_right inter_subset_right)
      (inter_subset_inter Subset.rfl hi) (inter_subset_inter Subset.rfl hj)
  have := h.split.cols (d := d) S
  omega

theorem one_one (ha : Thin d.a S) (hb : Thin d.b T) : (cells d S T).card + 12 ≤ n := by
  have := ha.strip_bound (d := d)
  have := hb.cols (d := d) ha.size
  omega

theorem two_ones (h : Supply d.a 1) (k : Supply d.b 1) : 15 ≤ n := by
  obtain ⟨A⟩ := bank (d := d) h
  obtain ⟨B⟩ := bank (d := cyc d) k
  obtain ⟨S,hs⟩ := A.one_partition rfl
  obtain ⟨T,ht⟩ := B.one_partition rfl
  have he : 3 ≤ (cells d S T).card := (rect_pair d hs.size ht.size).lower
  have := one_one (d := d) hs ht
  omega

theorem two_three (hs : S.card = 2) (ht : T.card = 3) (h : Split d.b T) :
    7 ≤ (occurs d.a S).card := by
  have h₁ := rect_23 d hs ht
  have h₂ : 2 ≤ (cells d S Tᶜ).card :=
    hs.ge.trans (rect_lower' d S (by rw [card_compl,Fintype.card_fin,ht]))
  exact (Nat.add_le_add h₁ h₂).trans (h.cols _)

theorem split23 (hs : S.card = 2) (ht : T.card = 3)
    (h : Split d.a S) (k : Split d.b T) : 14 ≤ n :=
  (Nat.add_le_add (two_three (d := d) hs ht k)
    (two_three (d := d) (two_compl hs) ht k)).trans h.count

theorem split32 (hs : S.card = 3) (ht : T.card = 2)
    (h : Split d.a S) (k : Split d.b T) : 14 ≤ n := by
  have revsplit {a : Fin n → V} {S} (h : Split a S) : Split (fun i => bar (a i)) S :=
    fun i => (h i).imp On.bar On.bar
  exact split23 (d := rev d) ht hs (revsplit k) (revsplit h)

theorem split33 (hs : S.card = 3) (ht : T.card = 3)
    (h : Split d.a S) (k : Split d.b T) (s : Supply d.a 2) : 14 ≤ n := by
  have h₁ := rect_33 d s hs ht
  have h₂ : 3 ≤ (cells d S Tᶜ).card :=
    hs.ge.trans (rect_lower' d S (by rw [card_compl,Fintype.card_fin,ht]))
  have h₃ : 4 ≤ (occurs d.a Sᶜ).card := by
    have he := strip d Sᶜ
    rwa [card_compl,Fintype.card_fin,hs] at he
  have := h.count
  have := k.cols (d := d) S
  omega

end QuaternionComplexity.H
