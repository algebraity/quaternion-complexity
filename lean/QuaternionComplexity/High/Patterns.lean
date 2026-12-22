import QuaternionComplexity.High.Counts

/-! Distinct directions in every mode of a three-term rectangle.
If a pair of coordinates has only one mixed wire, exactly one term
uses that mixed direction and the other two use different axes. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset
variable {n : ℕ} {d : Decomp n} {a : Fin n → V} {A B R : Finset (Fin n)} {S : Region}
    {i j : Fin n}

theorem third (hc : R.card = 3) (hi : i ∈ R) (hj : j ∈ R) (ne : i ≠ j) :
    ∃ k ∈ R, k ≠ i ∧ k ≠ j ∧ R = {i,j,k} := by
  have hj' : j ∈ R.erase i := mem_erase.mpr ⟨ne.symm,hj⟩
  obtain ⟨k,hk⟩ := card_eq_one.mp (show ((R.erase i).erase j).card = 1 by
    rw [card_erase_of_mem hj',card_erase_of_mem hi,hc])
  have hm := mem_erase.mp (show k ∈ (R.erase i).erase j by rw [hk]; simp)
  exact ⟨k,mem_of_mem_erase hm.2,(mem_erase.mp hm.2).1,hm.1,
    by rw [← hk,insert_erase hj',insert_erase hi]⟩

def Different (a : Fin n → V) (R : Finset (Fin n)) :=
  ∀ i ∈ R, ∀ j ∈ R, i ≠ j → ∀ z : V, ∀ c e : ℚ, a i = c • z → a j = e • z → False

theorem Box.input_diff (h : Box d A B) (hc : (A ∩ B).card = 3) :
    Different d.a (A ∩ B) ∧ Different d.b (A ∩ B) := by
  constructor
  · intro i hi j hj ne z a b ha hb
    obtain ⟨k,_,_,_,e⟩ := third hc hi hj ne
    obtain ⟨x,_,_,_,_,_,hx,_,hn,_⟩ := h.expose e
    obtain ⟨y,_,_,_,_,_,_,_,hy,_⟩ := h.expose (i := i) (j := k) (t := j)
      (by rw [e]; ext; simp; tauto)
    have nb : b ≠ 0 := fun hb' => hy (by rw [hb,hb',zero_smul,zero_pairing])
    rw [hb,pairing_smul_left] at hx
    exact hn (by rw [ha,pairing_smul_left,(mul_eq_zero.mp hx).resolve_left nb,mul_zero])
  intro i hi j hj ne z a b ha hb
  obtain ⟨k,_,_,_,e⟩ := third hc hi hj ne
  obtain ⟨_,x,_,_,_,_,_,hx,_,hn,_⟩ := h.expose (i := k) (j := j) (t := i)
    (by rw [e]; ext; simp; tauto)
  obtain ⟨_,y,_,_,_,_,_,_,_,hy,_⟩ := h.expose (i := i) (j := k) (t := j)
    (by rw [e]; ext; simp; tauto)
  have nb : b ≠ 0 := fun hb' => hy (by rw [hb,hb',zero_smul,zero_pairing])
  rw [hb,pairing_smul_left] at hx
  exact hn (by rw [ha,pairing_smul_left,(mul_eq_zero.mp hx).resolve_left nb,mul_zero])

theorem Box.output_diff (h : Box d A B) (hc : (A ∩ B).card = 3) :
    Different d.c (A ∩ B) := by
  intro i hi j hj ne z a b ha hb
  obtain ⟨k,hk,_,_,e⟩ := third hc hi hj ne
  obtain ⟨x,hx,ox,_⟩ := h.left 0
  obtain ⟨y,hy,oy,perp⟩ := h.right (K z x)
  have hz : pairing z (K x y) = 0 := by rw [pairing_comm,cyclic,cyclic]; exact perp
  have hh : ∀ t ∈ A ∩ B, t ≠ k → pairing (d.c t) (K x y) = 0 := by
    intro t ht nt
    rw [e] at ht
    simp [nt] at ht
    rcases ht with rfl|rfl
    · rw [ha,pairing_smul_left,hz,mul_zero]
    rw [hb,pairing_smul_left,hz,mul_zero]
  have off := (h.columns hc.le hk).2 _ hh
  have norm := column (d := d) ox oy k hh
  rw [off,mul_zero] at norm
  exact hy (cancel hx (pairing_self_zero _ norm))

theorem Different.axes (h : Different a R) (hi : i ∈ R) (hj : j ∈ R) (ne : i ≠ j)
    {p q} (hp : On {p} (a i)) (hq : On {q} (a j)) : p ≠ q := by
  rintro rfl
  exact h i hi j hj ne _ _ _ hp.eq_axis hq.eq_axis

theorem Band.mixed (h : Band a S) (sub : R ⊆ occurs a S) (hc : R.card = 3)
    (sep : Different a R) :
    ∃ t ∈ R, ¬Pure (a t) ∧ ∀ j ∈ R, j ≠ t → Pure (a j) := by
  have ex : ∃ t ∈ R, ¬Pure (a t) := by
    by_contra! hall
    choose f hf using fun t : R => hall t.val t.property
    have hinj : Function.Injective f := by
      intro i j he
      by_contra ne
      exact sep.axes i.property j.property (fun h => ne (Subtype.ext h)) (hf i) (hf j) he
    have hf' (t : R) : f t ∈ S := by
      obtain ⟨p,hp,hn⟩ := mem_occurs.mp (sub t.property)
      rwa [← mem_singleton.mp ((hf t).entry hn)]
    have hi : Function.Injective (fun t : R => (⟨f t,hf' t⟩ : S)) :=
      fun i j e => hinj (congrArg Subtype.val e)
    have := Fintype.card_le_of_injective _ hi
    simp [hc,h.size] at this
  obtain ⟨t,ht,hm⟩ := ex
  refine ⟨t,ht,hm,?_⟩
  intro j hj ne
  obtain ⟨z,hz⟩ := h.single
  obtain ⟨c,he⟩ := (hz t (sub ht)).resolve_left hm
  rcases hz j (sub hj) with he'|⟨e,he'⟩
  · exact he'
  exact (sep j hj t ht ne _ _ _ he' he).elim

end QuaternionComplexity.H
