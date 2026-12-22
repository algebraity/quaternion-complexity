import QuaternionComplexity.Eight.Edge

noncomputable section
namespace QuaternionComplexity.H
open Finset

variable {d : Decomp 8} {B : Bank d 6} {u v w x y z p q r s : V} {A : S8}

theorem Edge8.reflect (h : Edge8 B p s x y) (l : Edge8 B p s z w)
    (m : Edge8 B q s u v) (a : Halves d p q A)
    (hz : z ≠ x) (hz' : z ≠ y) (ns : s ≠ 0) (sp : pairing s p = 0) (sq : pairing s q = 0) :
    Reflected p s x y ∧ Reflected q s u v := by
  obtain ⟨r,fr⟩ := Quad.complete a.first.ne a.second.ne ns a.perp (flip sp) (flip sq)
  obtain ⟨e,he,hi,hj,ha,et⟩ := h.trace a.first (flip fr.rs) sp
  obtain ⟨f,hf,fi,fj,fa,ft⟩ := l.trace a.first (flip fr.rs) sp
  obtain ⟨g,hg,_,_,ga,gt⟩ := m.trace a.second (flip fr.rs) sq
  have dis : Disjoint e.ids f.ids := by
    obtain ⟨wx,wy⟩ := h.apart l hz hz'
    apply disjoint_left.mpr
    intro i he hf
    have hh : B.wire i = x ∨ B.wire i = y := by
      rcases mem_insert.mp he with rfl|h
      · exact .inl hi
      exact .inr (by rw [mem_singleton.mp h,hj])
    rcases mem_insert.mp hf with rfl|h'
    · rw [fi] at hh; exact hh.elim hz hz'
    rw [mem_singleton.mp h',fj] at hh
    exact hh.elim wx wy
  obtain ⟨k,hk⟩ := Cover8.extend a.second.card hg
  exact (a.reflection fr (Cover8.build a.first.card he hf dis) hk ha fa ga).imp et gt

theorem Edge8.equal_norm (h : Edge8 B p s x y) (sp : pairing s p = 0)
    (hr : Reflected p s x y) (xy : pairing x y = 0) {a b : ℚ}
    (he : s = a • x + b • y) :
    a^2 * pairing x x = b^2 * pairing y y := by
  unfold Reflected at hr
  rw [he,pairing_add_left,pairing_smul_left,pairing_smul_left] at sp
  rw [he,pairing_add_right,pairing_add_right,pairing_smul_right,pairing_smul_right,
    pairing_smul_right,pairing_smul_right,xy,flip xy,mul_zero,mul_zero,add_zero,zero_add,
    div_add_div _ _ h.xp h.yp,div_eq_zero_iff] at hr
  have ee := hr.resolve_right (mul_ne_zero h.xp h.yp)
  apply mul_right_cancel₀ h.yp
  linear_combination a * ee - (b * pairing y y) * sp

end QuaternionComplexity.H
