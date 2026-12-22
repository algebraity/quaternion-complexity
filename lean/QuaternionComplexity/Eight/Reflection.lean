import QuaternionComplexity.Eight.Pieces

/-! An interpolation argument in the three-space perpendicular to s.
If the four pair sums satisfy a linear relation, interpolate the first
three coefficients by a slice. Only the last two terms can survive, so
the slice is singular. This proves the reflection constraints over ℚ. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset

variable {d : Decomp 8} {p q r s x : V} {A : S8} {e f g k : Duo} {a b c : ℚ}

def interp8 (p q r : V) (u v w : ℚ) := u • p + v • q + w • r

theorem Halves.interp (h : Halves d p q A) (he : e.ids ⊆ A) (ha : e.level d p r a)
    (u v w : ℚ) : e.level d p (interp8 p q r u v w) (u + w * a) := by
  intro i hi
  simp only [interp8,pairing_add_right,pairing_smul_right,ha i hi,h.out (he hi)]
  ring

theorem Halves.interpolate (h : Halves d p q A) (l : Cover8 A e f) (m : Cover8 Aᶜ g k)
    (he : e.level d p r a) (hf : f.level d p r c) (hg : g.level d q r b) (ac : a ≠ c)
    (E F G : ℚ) : ∃ x, e.level d p x E ∧ f.level d p x F ∧ g.level d q x G := by
  let w := (E-F)/(a-c)
  let u := E - w*a
  let v := G - w*b
  have hw : w*(a-c) = E-F := div_mul_cancel₀ _ (sub_ne_zero.mpr ac)
  have he' := h.interp l.sub he u v w
  have hf' := h.interp l.swap.sub hf u v w
  have hg' := h.swap.interp m.sub hg v u w
  rw [show u + w*a = E by unfold u; ring] at he'
  rw [show u + w*c = F by unfold u; linear_combination -hw] at hf'
  rw [show v + w*b = G by unfold v; ring,show interp8 q p r v u w = interp8 p q r u v w by
    unfold interp8; rw [add_comm (v • q)]] at hg'
  exact ⟨_,he',hf',hg'⟩

theorem Duo.level_zero (t : Tight d p A) (sub : e.ids ⊆ A)
    (he : e.level d p 0 a) : a = 0 := by
  have hh := he _ e.fst
  rw [pairing_zero] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_right (t.active (sub e.fst)).1

theorem Halves.reflection (h : Halves d p q A) (fr : Quad p q r s)
    (l : Cover8 A e f) (m : Cover8 Aᶜ g k)
    (he : e.level d p r a) (hf : f.level d p r c) (hg : g.level d q r b) :
    e.trace d p s = 0 ∧ g.trace d q s = 0 := by
  obtain ⟨w,hk⟩ := h.level_partner fr l m he hf hg
  have l' : Cover8 Aᶜᶜ e f := by simpa
  have kp := h.partner fr l m he hf hg
  have gp := h.partner fr l m.swap he hf hk
  have fp := h.swap.partner fr.swap m l' hg hk he
  have ep := h.swap.partner fr.swap m l'.swap hg hk hf
  obtain ⟨x,xe,xf,xg⟩ := h.interpolate l m he hf hg (h.diff fr l m he hf hg)
    (e.trace d p s) (f.trace d p s) (g.trace d q s)
  obtain ⟨y,hy,off⟩ := exists_perp ![d.b k.i,d.b k.j] (by decide)
  have off' := Duo.zero_part (e := k) (d := d) (y := y) (off 0) (off 1)
  have zero (z : V) : pairing (K x y) (K s z) = 0 := by
    have rel := h.trace_eq fr l m ep fp gp kp y z
    rw [off' q s z,mul_zero] at rel
    rw [h.parts l m,Duo.scale_part xe,Duo.scale_part xf,Duo.scale_part xg,off']
    exact rel
  have hh := zero (K (K x y) s)
  rw [undo',pairing_smul_right] at hh
  have hx := cancel' hy (pairing_self_zero _ ((mul_eq_zero.mp hh).resolve_left (pairing_self_ne fr.ns)))
  rw [hx] at xe xg
  exact ⟨Duo.level_zero h.first l.sub xe,Duo.level_zero h.second m.sub xg⟩

end QuaternionComplexity.H
