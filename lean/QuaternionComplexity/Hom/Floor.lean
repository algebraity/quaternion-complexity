import QuaternionComplexity.Hom.Keep

/-! With at most eleven gates there would be at most two gates
other than the nine outputs. Projecting onto the square coefficients
then yields a five-gate computation of a forbidden Walsh triple. -/
noncomputable section
namespace QuaternionComplexity.Hom
open Imag Finset
open scoped Classical

variable {S : Set Signal} {G P : Finset Signal} {A B : Finset ℕ} {u v w : Signal}

theorem Run.must_input (h : Run S G P) (hk : (extras G).card ≤ 1)
    (hu : u ∈ S) (hv : v ∈ S) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (fresh : ¬Old S (a • L u + b • L v)) : (∃ i, u = input i) ∨ ∃ i, v = input i := by
  have nz : u.1 ≠ 0 := by
    intro e
    apply fresh
    right
    exact ⟨v,hv,by rw [L_zero e,smul_zero,zero_add,label_smul (.inr rfl) hb]⟩
  have nz' : v.1 ≠ 0 := by
    intro e
    apply fresh
    right
    exact ⟨u,hu,by rw [L_zero e,smul_zero,add_zero,label_smul (.inr rfl) ha]⟩
  rcases h.nonzero hu nz with hi|hm
  · exact .inl hi
  rcases h.nonzero hv nz' with hi|hn
  · exact .inr hi
  have e := card_le_one.mp hk _ hm _ hn
  subst v
  apply False.elim
  apply fresh
  rw [← add_smul]
  by_cases t : a + b = 0
  · exact .inl (by rw [t,zero_smul])
  exact .inr ⟨_,hu,label_smul (.inr rfl) t _⟩

theorem Keep.new_gate (h : Run S G P) (k : Keep S A) (hk : (extras G).card ≤ 1)
    (hu : u ∈ S) (hv : v ∈ S) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hl : L w = a • L u + b • L v) (hd : D w = a • D u + b • D v)
    (fresh : ¬Old S (L w)) :
    ∃ B, Keep (insert w S) B ∧ A ⊆ B ∧ B.card ≤ A.card+1 := by
  obtain ⟨x,hx⟩ := h.slot hk
  rw [hl] at fresh
  rcases h.must_input hk hu hv ha hb fresh with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [(input_eq i).1] at hl
    rw [(input_eq i).2,smul_zero,zero_add] at hd
    exact k.new_axis hx hb hv hl (hd.symm ▸ scalar_label (k.built.axes_sub zero_in) (k.diag _ hv))
  rw [(input_eq i).1,add_comm] at hl
  rw [(input_eq i).2,smul_zero,add_zero] at hd
  exact k.new_axis hx ha hu hl (hd.symm ▸ scalar_label (k.built.axes_sub zero_in) (k.diag _ hu))

def TargetBudget (S : Set Signal) (G : Finset Signal) :=
  ∃ A, Keep S A ∧ A.card ≤ 5 + (extras G).card + (A ∩ tags).card

theorem budget_step {G'} (k : Keep (insert w S) B) (hab : A ⊆ B) (hc : B.card ≤ A.card+1)
    (he : (extras G').card = (extras G).card+1)
    (bound : A.card ≤ 5 + (extras G).card + (A ∩ tags).card) :
    TargetBudget (insert w S) G' := by
  have := card_le_card (inter_subset_inter hab (Subset.refl tags))
  exact ⟨B,k,by omega⟩

theorem Run.afford (h : Run S G P) (hk : (extras G).card ≤ 2) : TargetBudget S G := by
  induction h with
  | start =>
    exact ⟨axes,Keep.base,by rw [show axes.card = 5 by decide];omega⟩
  | mul t hu hv ih =>
    obtain ⟨A,k,b⟩ := ih hk
    have e := D_mul (t.reds hu) (t.reds hv)
    refine ⟨A,k.old k.built Subset.rfl ?_ (.inl (L_zero rfl)),b⟩
    rw [e]
    exact k.prod _ hu _ hv
  | @gate S G P u v a b t hu hv ha hb ih =>
    let w := a • u + b • v
    change (extras (insert w G)).card ≤ 2 at hk
    change TargetBudget (insert w S) (insert w G)
    have sub := card_le_card (extra_insert w G)
    obtain ⟨A,k,bound⟩ := ih (sub.trans hk)
    by_cases hmem : w ∈ G
    · change TargetBudget (insert w S) (insert w G)
      rw [Set.insert_eq_of_mem (t.gates _ hmem),insert_eq_of_mem hmem]
      exact ⟨_,k,bound⟩
    obtain ⟨c,hc,ea⟩ := Mod3.scale ha
    obtain ⟨d,hd,eb⟩ := Mod3.scale hb
    have ru := t.reds hu
    have rv := t.reds hv
    have dm : D w = _ := D_mix ru rv ea eb
    by_cases old : Old S (L w)
    · have built : Built (insert (label (D w)) A) := by
        rw [dm]
        have z := k.built.axes_sub zero_in
        exact k.built.insert_sum (scalar_label z (k.diag _ hu)) (scalar_label z (k.diag _ hv))
      have kb := k.old built (subset_insert _ _) (mem_insert_self _ _) old
      by_cases e : Extra w
      · exact budget_step kb (subset_insert ..) (card_insert_le ..) (extra_card hmem e) bound
      obtain ⟨i,hi⟩ := not_not.mp e
      refine ⟨_,kb,?_⟩
      by_cases hit : label (D w) ∈ A
      · rw [insert_eq_of_mem hit]
        omega
      have tag : label (D w) ∈ tags := hi.tag.resolve_left (by
        intro z;exact hit (by rw [z];exact k.built.axes_sub (by decide)))
      have inc : insert (label (D w)) (A ∩ tags) ⊆ insert (label (D w)) A ∩ tags := by
        intro x hx
        rcases mem_insert.mp hx with rfl|hx
        · exact mem_inter.mpr ⟨mem_insert_self _ _,tag⟩
        exact mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩
      have card := card_le_card inc
      rw [card_insert_of_notMem (by simp [hit])] at card
      rw [card_insert_of_notMem hit]
      omega
    have ex : Extra w := by
      rintro ⟨_,h⟩
      exact old (.inl (L_zero h.lin))
    have ec := extra_card hmem ex
    have m : (extras G).card ≤ 1 := by omega
    obtain ⟨B,r,s,y⟩ := Keep.new_gate t k m hu hv hc hd (red_mix ru rv ea eb).1 dm old
    exact budget_step r s y ec bound

theorem twelve (h : Run S G P) (o : Outputs S) : 12 ≤ G.card := by
  by_contra! low
  have := h.extra_count o
  have k : (extras G).card ≤ 2 := by omega
  obtain ⟨A,b,le⟩ := h.afford k
  have sub : tags ⊆ A := by
    intro i hi
    obtain ⟨j,rfl⟩ := tags_eq i hi
    obtain ⟨w,hw,t⟩ := o (corner j)
    rw [← t.diag]
    exact b.diag _ hw
  have k' := card_le_card (inter_subset_right (s₁ := A) (s₂ := tags))
  rw [show tags.card = 3 by decide] at k'
  exact b.built.no_triple (D := [16,20,32]) (by omega) (by decide)
    (fun i hi => sub (by simpa [tags] using hi))

end QuaternionComplexity.Hom
