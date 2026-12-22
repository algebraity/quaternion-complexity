import QuaternionComplexity.Hom.Five

/-! If at most five gates are left over, none of their linear
parts is dispensable. In particular two different available wires
cannot have nonzero linear parts cancelling at a target gate. -/
noncomputable section
namespace QuaternionComplexity.Hom
open Imag Finset
open scoped Classical

structure Tight (S : Set Signal) (G P : Finset Signal) : Prop where
  run : Run S G P
  outputs : Outputs S
  prod : P.card ≤ 9
  spare : (extras G).card ≤ 5

variable {S : Set Signal} {G P : Finset Signal} {u v : Signal} {j : Fin 9}

theorem Tight.indispensable (t : Tight S G P) (hu : u ∈ extras G) :
    idL u ∉ axes ∧ ∀ v ∈ extras G, idL u = idL v → (∃ c : ℚ, u.1 = c • v.1) → u = v := by
  have no : ¬Enough ((extras G).erase u) G := by
    intro h
    have e := five t.run t.outputs t.prod h
    rw [card_erase_of_mem hu] at e
    have := t.spare
    omega
  have sufficient (h : idL u ∈ axes ∨
      ∃ v ∈ (extras G).erase u, idL u = idL v ∧ ∃ c : ℚ, u.1 = c • v.1) : False := by
    apply no
    refine ⟨erase_subset ..,fun w hw => ?_⟩
    by_cases e : w = u
    · rwa [e]
    exact .inr ⟨w,mem_erase.mpr ⟨e,hw⟩,rfl,1,(one_smul ℚ w.1).symm⟩
  refine ⟨fun h => sufficient (.inl h),?_⟩
  intro v hv he hc
  by_contra ne
  exact sufficient (.inr ⟨v,mem_erase.mpr ⟨Ne.symm ne,hv⟩,he,hc⟩)

theorem Tight.origin (t : Tight S G P) (hu : u ∈ S) (hz : u.1 = 0) :
    (∃ i, Shows u i) ∨ u ∈ P := by
  rcases t.run.split hu with ⟨i,rfl⟩|hg|hp
  · have := congrFun hz i
    simp [input,axis] at this
  · by_cases he : Extra u
    · exact ((t.indispensable (mem_filter.mpr ⟨hg,he⟩)).1
        (by rw [idL,L_zero hz];exact zero_in)).elim
    exact .inl (not_not.mp he)
  exact .inr hp

theorem Tight.same (t : Tight S G P) (hu : u ∈ S) (hv : v ∈ S)
    (nu : u.1 ≠ 0) (nv : v.1 ≠ 0) (e : idL u = idL v)
    (hc : ∃ c : ℚ, u.1 = c • v.1) : u = v := by
  have im (i) : idL (input i) ∈ axes := by rw [idL,(input_eq i).1];exact axis_in _
  rcases t.run.nonzero hu nu with ⟨i,rfl⟩|hx <;>
    rcases t.run.nonzero hv nv with ⟨k,rfl⟩|hy
  · have same : ∀ i k, idL (input i) = idL (input k) → i = k := by
      intro i k eq
      rw [idL,idL,(input_eq i).1,(input_eq k).1] at eq
      exact (show ∀ i k : Fin 4, label (axis i) = label (axis k) → i = k by decide) i k eq
    rw [same i k e]
  · exact ((t.indispensable hy).1 (e ▸ im i)).elim
  · exact ((t.indispensable hx).1 (e.symm ▸ im k)).elim
  exact (t.indispensable hx).2 _ hy e hc

theorem Tight.no_cancel (t : Tight S G P) (hu : u ∈ S) (hv : v ∈ S)
    {a b : ℚ} (ha : Scale a) (hb : Scale b) (h : Shows (a • u + b • v) j) :
    u.1 = 0 ∧ v.1 = 0 := by
  have e : a • u.1 + b • v.1 = 0 := h.lin
  by_cases nu : u.1 = 0
  · rw [nu,smul_zero,zero_add] at e
    exact ⟨nu,(smul_eq_zero.mp e).resolve_left hb.ne⟩
  have nv : v.1 ≠ 0 := by
    intro eq
    rw [eq,smul_zero,add_zero] at e
    exact nu ((smul_eq_zero.mp e).resolve_left ha.ne)
  obtain ⟨c,cn,hc⟩ := Mod3.scale ha
  obtain ⟨d,dn,hd⟩ := Mod3.scale hb
  have l := (red_mix (t.run.reds hu) (t.run.reds hv) hc hd).1.symm.trans (L_zero h.lin)
  have id : idL u = idL v := by
    have eq := congrArg label (eq_neg_of_add_eq_zero_left l)
    rwa [neg_label (.inr rfl),label_smul (.inr rfl) cn,label_smul (.inr rfl) dn] at eq
  have p : u.1 = (a⁻¹ * -b) • v.1 := by
    rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_left e,inv_smul_smul₀ ha.ne]
  have same := t.same hu hv nu nv id ⟨_,p⟩
  subst v
  rw [← add_smul] at e
  have zero := (smul_eq_zero.mp e).resolve_right nu
  rw [← add_smul,zero,zero_smul] at h
  exact (h.target.no_affine ⟨0,0,by simp⟩).elim

end QuaternionComplexity.Hom
