import QuaternionComplexity.Hamilton.Tight
import QuaternionComplexity.Hamilton.Helpers

/-! A common proof for four and five double directions at ten products.
Choose four doubled factors. Every dual slice to these four contains
the same two residual terms, forcing all the slices into one hyperplane. -/
noncomputable section
namespace QuaternionComplexity.H.Bank
open Finset

variable {n g : ℕ} {d : Decomp n} (B : Bank d g)

theorem no_four (hn : n = 10) (S : Finset V) (hs : S.card = 4)
    (hd : ∀ v ∈ S, B.occ v = 2) : False := by
  have mass₂ (T : Finset V) (hT : T ⊆ S) : (B.terms T).card = T.card * 2 := by
    rw [← B.mass, sum_congr rfl (show ∀ v ∈ T, B.occ v = 2 from fun v hv => hd v (hT hv))]
    simp
  have hc : (univ \ B.terms S).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,mass₂ S Subset.rfl,hs,hn]
  obtain ⟨s,t,hst,he⟩ := card_eq_two.mp hc
  let W (i : S) := univ \ B.terms (S.erase i.val)
  have rem (i : S) : s ∈ W i ∧ t ∈ W i := by
    have sub : univ \ B.terms S ⊆ W i := by
      apply sdiff_subset_sdiff Subset.rfl
      intro a ha
      have h : B.wire a ∈ S.erase i.val := (mem_filter.mp ha).2
      exact mem_filter.mpr ⟨mem_univ _,mem_of_mem_erase h⟩
    rw [he] at sub
    exact ⟨sub (by simp),sub (by simp)⟩
  have tight (i : S) (x : V) (hx : x ≠ 0)
      (ho : ∀ j : S, j ≠ i → pairing j.val x = 0) : Tight d x (W i) := by
    refine ⟨hx,?_,?_⟩
    · unfold W
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
        mass₂ _ (erase_subset _ _),card_erase_of_mem i.property,hs,hn]
    intro k hk
    have hm : B.wire k ∈ S.erase i.val := by simpa [W,terms] using hk
    obtain ⟨c,e⟩ := B.repr k
    rw [e,pairing_smul_left,ho ⟨_,mem_of_mem_erase hm⟩
      (fun h => (mem_erase.mp hm).1 (congrArg Subtype.val h)),mul_zero]
  have nonzero : K (d.b s) (d.c t) ≠ 0 := by
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨x,hx,ho⟩ := exists_perp (fun j : ↥(S.erase v) => j.val) (by
      rw [Fintype.card_coe,card_erase_of_mem hv,hs]; decide)
    let i : S := ⟨v,hv⟩
    have h := tight i x hx (fun j hj =>
      ho ⟨j.val,mem_erase.mpr ⟨fun he => hj (Subtype.ext he),j.property⟩⟩)
    exact fun e => (h.active (rem i).2).2.2 (cancel (h.active (rem i).1).2.1 e)
  have h4 : 4 < Fintype.card S := by
    apply excess_of_single (fun j : S => j.val) _ _ _ nonzero
    · intro x hx
      by_contra he
      have h := B.slice x he S (fun v hv => hx ⟨v,hv⟩)
      rw [B.mass,mass₂ S Subset.rfl,hs] at h
      omega
    intro i x ho
    by_cases hx : x = 0
    · simp [hx]
    exact (tight i x hx ho).orthogonal (rem i).1 (rem i).2 hst
  simp [hs] at h4

theorem ten_no_triple (hn : n = 10) (hc : B.used.card ≤ 7) (u : V) : B.occ u ≤ 2 := by
  by_contra! hu
  have h := (B.pos _).mp (show 0 < B.occ u by omega)
  have hs := sum_le_card_nsmul (B.used.erase u) B.occ 1 (fun v hv => by
    have := B.two (mem_erase.mp hv).1
    omega)
  simp only [smul_eq_mul,mul_one,card_erase_of_mem h] at hs
  have e := add_sum_erase B.used B.occ h
  rw [B.total Subset.rfl] at e
  have := e.symm.le.trans (Nat.add_le_add_left hs (B.occ u))
  have := B.one u
  omega

def doubles := B.used.filter (fun v => B.occ v = 2)

theorem ten_mass (hn : n = 10) (hc : B.used.card ≤ 7) :
    n = B.used.card + B.doubles.card := by
  refine (B.total (Subset.refl B.used)).symm.trans ?_
  unfold doubles
  have e : B.used.card = ∑ _ ∈ B.used, (1 : ℕ) := by simp
  rw [card_filter,e,← sum_add_distrib]
  apply sum_congr rfl
  intro v hv
  have := (B.pos _).mpr hv
  have := B.ten_no_triple hn (by omega) v
  split <;> omega
theorem ten_used (hn : n = 10) : 7 ≤ B.used.card := by
  by_contra! hc
  have mass := B.ten_mass hn (by omega)
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq (by omega : 4 ≤ B.doubles.card)
  exact B.no_four hn S hs (fun v hv => (mem_filter.mp (hS hv)).2)

end QuaternionComplexity.H.Bank
