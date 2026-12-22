import QuaternionComplexity.High.Coords

/-! Rank bounds for coordinate rectangles, including the support cost
of the three-by-three case. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset
variable {n g : ℕ} {S T : Region} {a : Fin n → V}

abbrev cells (d : Decomp n) (S T : Region) := occurs d.a S ∩ occurs d.b T

theorem strip (d : Decomp n) (S : Region) :
    required (4-S.card) ≤ (occurs d.a S).card := by
  have h := left_cap d (cut S) (univ \ occurs d.a S) (by
    intro i hi x hx
    exact on_off d.a (cut_flat.mp hx) i (mem_sdiff.mp hi).2)
  rw [card_compl,Fintype.card_fin] at h
  have := card_sdiff_add_card_eq_card (subset_univ (occurs d.a S))
  rw [card_univ,Fintype.card_fin] at this
  omega

theorem strip_one (d : Decomp n) (i : Fin 4) : 4 ≤ (occurs d.a {i}).card := by
  have h := strip d {i}
  rwa [card_singleton] at h

theorem strip_two (d : Decomp n) (hs : S.card = 2) : 6 ≤ (occurs d.a S).card := by
  have h := strip d S
  rwa [hs] at h

theorem strips (d : Decomp n) (S T : Region) : Block d (cut S) (place T) (cells d S T) := by
  intro x hx y i hi
  by_cases ha : i ∈ occurs d.a S
  · exact .inr (on_off d.b (place_on T y) i (fun h => hi (mem_inter.mpr ⟨ha,h⟩)))
  exact .inl (on_off d.a (cut_flat.mp hx) i ha)

theorem rect_lower (d : Decomp n) (hs : 1 ≤ S.card) (T : Region) :
    T.card ≤ (cells d S T).card := by
  apply (strips d S T).lower (place_inj T)
  rw [card_compl,Fintype.card_fin]
  omega

theorem rect_pair (d : Decomp n) (hs : S.card = 2) (ht : T.card = 2) :
    Box d (occurs d.a S) (occurs d.b T) := ⟨broad_pair _ hs,broad_pair _ ht⟩

theorem rect_23 (d : Decomp n) (hs : S.card = 2) (ht : T.card = 3) :
    5 ≤ (cells d S T).card := by
  have h := (strips d S T).pencil (place_inj T) (by rw [card_compl,Fintype.card_fin,hs])
    ht.ge
  rwa [ht] at h

theorem bar_occurs (a : Fin n → V) (S : Region) : occurs (fun i => bar (a i)) S = occurs a S := by
  have nz (v : V) (i) : bar v i ≠ 0 ↔ v i ≠ 0 := by fin_cases i <;> simp [bar,conjQ]
  ext
  simp [mem_occurs,nz]

theorem rev_cells (d : Decomp n) (S T : Region) : cells (rev d) T S = cells d S T := by
  unfold cells
  simp only [rev,bar_occurs,inter_comm]

theorem rect_lower' (d : Decomp n) (S : Region) (ht : 1 ≤ T.card) :
    S.card ≤ (cells d S T).card := by
  rw [← rev_cells]
  exact rect_lower _ ht S

theorem rect_32 (d : Decomp n) (hs : S.card = 3) (ht : T.card = 2) :
    5 ≤ (cells d S T).card := by
  rw [← rev_cells]
  exact rect_23 _ ht hs

theorem Bank.inside_count {d : Decomp n} (B : Bank d g)
    (R : Finset (Fin n)) (hr : R ⊆ occurs d.a S) (hinj : Set.InjOn B.wire ↑R) :
    R.card ≤ S.card + g := by
  obtain ⟨U,hU,hb⟩ := B.pool.extras
  have sub : Set.MapsTo B.wire ↑R ↑(S.image basis ∪ U) := by
    intro i hi
    rcases hb _ (B.mem i) with ⟨j,hj⟩|hu
    · obtain ⟨k,hk,hne⟩ := mem_occurs.mp (hr hi)
      obtain ⟨c,hc⟩ := B.repr i
      have he : j = k := by
        by_contra ne
        exact hne (by simp [hc,hj,basis,ne])
      rw [hj,he]
      exact mem_union_left _ (mem_image_of_mem _ hk)
    exact mem_union_right _ hu
  exact (card_le_card_of_injOn _ sub hinj).trans
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le hU))

theorem rect_33 (d : Decomp n) (h : Supply d.a 2) (hs : S.card = 3) (ht : T.card = 3) :
    7 ≤ (cells d S T).card := by
  obtain ⟨B⟩ := bank (d := d) h
  let R := cells d S T
  have hc : 6 ≤ R.card := by
    have h := (strips d S T).three (place_inj T) (by rw [card_compl,Fintype.card_fin,hs]) ht.ge
    rwa [ht] at h
  by_contra! hn
  have hi : Set.InjOn B.wire ↑R := by
    intro i hi j hj he
    by_contra ne
    have hb : Block d (Fin.cons (B.wire i) (cut S)) (place T) ((R.erase i).erase j) := by
      intro x hx y k hk
      obtain ⟨hz,hx⟩ := Flat.cons.mp hx
      by_cases hki : k = i
      · left; subst k
        obtain ⟨c,e⟩ := B.repr i
        rw [e,pairing_smul_left,hz,mul_zero]
      by_cases hkj : k = j
      · left; subst k
        obtain ⟨c,e⟩ := B.repr j
        rw [e,pairing_smul_left,← he,hz,mul_zero]
      exact strips d S T _ hx _ k (fun h => hk
        (mem_erase.mpr ⟨hkj,mem_erase.mpr ⟨hki,h⟩⟩))
    have e := hb.pencil (place_inj T) (by rw [card_compl,Fintype.card_fin,hs]) ht.ge
    have hm : j ∈ R.erase i := mem_erase.mpr ⟨Ne.symm ne,hj⟩
    change i ∈ R at hi
    rw [ht,card_erase_of_mem hm,card_erase_of_mem hi] at e
    change R.card < 7 at hn
    omega
  have := B.inside_count (S := S) R inter_subset_left hi
  omega

end QuaternionComplexity.H
