import QuaternionComplexity.Eight.Pairs

/-! The off-diagonal identity on three tight slices places a cross
product of two factors on the fourth axis. The diagonal identity then
forces equal normalized coordinates for the remaining two factors. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset

variable {d : Decomp 8} {p q r s x : V} {A B : S8} {e f g k : Duo} {a b c : ℚ}

structure Partners (d : Decomp 8) (s : V) (e : Duo) : Prop where
  rel : ∃ u v : ℚ, u ≠ 0 ∧ v ≠ 0 ∧
    d.c e.i = u • K s (d.b e.j) ∧ d.c e.j = v • K s (d.b e.i)

theorem Halves.partner (h : Halves d p q A) (fr : Quad p q r s)
    (l : Cover8 A e f) (m : Cover8 Aᶜ g k)
    (he : e.level d p r a) (hf : f.level d p r c) (hg : g.level d q r b) :
    Partners d s k := by
  have h₁ := h.cancel_pair fr l m he hg
  have h₂ := h.cancel_pair fr l.swap m hf hg
  have ac := h.diff fr l m he hf hg
  have aux (i j) (hi : i ∈ k.ids) (hj : j ∈ k.ids) (ne : i ≠ j) :
      ∃ u : ℚ, u ≠ 0 ∧ d.c i = u • K s (d.b j) := by
    have iq := m.swap.sub hi
    have jq := m.swap.sub hj
    let w := K (d.b j) (d.c i)
    have eq : pairing w q = 0 := h.second.orthogonal jq iq ne.symm
    have e₁ : pairing w (cut8 p q r a b) = 0 :=
      h₁.orthogonal (mem_union_right _ hj) (mem_union_right _ hi) ne.symm
    have e₂ : pairing w (cut8 p q r c b) = 0 :=
      h₂.orthogonal (mem_union_right _ hj) (mem_union_right _ hi) ne.symm
    rw [cut8_eval,eq,mul_zero,sub_zero] at e₁ e₂
    have ep : pairing w p = 0 := (mul_eq_zero.mp (show (a-c) * pairing w p = 0 by
      rw [sub_mul,← sub_eq_zero.mp e₁,← sub_eq_zero.mp e₂,sub_self])).resolve_left (sub_ne_zero.mpr ac)
    have er : pairing w r = 0 := by rw [ep,mul_zero,sub_zero] at e₁; exact e₁
    obtain ⟨u,hu⟩ := fr.span (flip ep) (flip eq) (flip er)
    have hb := (h.second.active jq).2.1
    have hc := (h.second.active iq).2.2
    have hw : w ≠ 0 := fun e => hc (cancel hb e)
    refine ⟨(pairing (d.b j) (d.b j))⁻¹ * u,
      mul_ne_zero (inv_ne_zero (pairing_self_ne hb)) (fun e => hw (by rw [hu,e,zero_smul])),?_⟩
    rw [mul_smul,← smul_K,← hu,show w = K (d.b j) (d.c i) from rfl,undo,
      inv_smul_smul₀ (pairing_self_ne hb)]
  obtain ⟨u,hu,ui⟩ := aux _ _ k.fst k.snd k.ne
  obtain ⟨v,hv,vj⟩ := aux _ _ k.snd k.fst k.ne.symm
  exact ⟨u,v,hu,hv,ui,vj⟩

theorem Tight.balance (h : Tight d x B) (sub : e.ids ⊆ B)
    (hx : pairing x s = 0) {u v : ℚ}
    (hi : d.c e.i = u • K s (d.b e.j)) (hj : d.c e.j = v • K s (d.b e.i)) :
    u * pairing (d.a e.i) x = -(v * pairing (d.a e.j) x) := by
  have ee := h.diagonal (sub e.fst)
  have ef := h.diagonal (sub e.snd)
  rw [← cyclic x,hi,pairing_smul_right] at ee
  rw [← cyclic x,hj,pairing_smul_right] at ef
  have pol := K_polar x (d.b e.i) s (d.b e.j)
  rw [hx,mul_zero,zero_mul] at pol
  rw [eq_neg_of_add_eq_zero_right pol] at ef
  have nz : pairing (K x (d.b e.i)) (K s (d.b e.j)) ≠ 0 := by
    intro hh
    rw [hh,mul_zero,mul_zero] at ee
    exact pairing_self_ne h.ne ee.symm
  apply mul_right_cancel₀ nz
  linear_combination ee - ef

theorem Halves.level_partner (h : Halves d p q A) (fr : Quad p q r s)
    (l : Cover8 A e f) (m : Cover8 Aᶜ g k)
    (he : e.level d p r a) (hf : f.level d p r c) (hg : g.level d q r b) :
    ∃ t, k.level d q r t := by
  obtain ⟨u,v,hu,hv,hi,hj⟩ := (h.partner fr l m he hf hg).rel
  have bal := h.second.balance m.swap.sub fr.qs hi hj
  have ht := h.cancel_pair fr l m he hg
  have bal' := ht.balance (e := k) subset_union_right (by
    rw [pairing_comm,cut8_eval,flip fr.rs,flip fr.ps,flip fr.qs]
    ring) hi hj
  rw [cut8_swap,h.swap.simple (m.swap.sub k.fst),h.swap.simple (m.swap.sub k.snd)] at bal'
  have eq : u * pairing (d.a k.i) r = -(v * pairing (d.a k.j) r) := by
    linear_combination bal' + b * bal
  refine ⟨k.slope d q r,?_⟩
  have ei : pairing (d.a k.i) r = k.slope d q r * pairing (d.a k.i) q :=
    (div_mul_cancel₀ _ (h.second.active (m.swap.sub k.fst)).1).symm
  intro i hit
  rcases mem_insert.mp hit with rfl|h'
  · exact ei
  rw [mem_singleton.mp h']
  apply mul_left_cancel₀ hv
  rw [ei,mul_left_comm] at eq
  rw [bal] at eq
  linear_combination eq

end QuaternionComplexity.H
