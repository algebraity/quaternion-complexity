import QuaternionComplexity.Eight.Growth

/-! The squared value of any signed dyadic scale reduces to 1 modulo
three. A witness for its residue consists of two integers, so no ring
homomorphism on all of ℚ is involved. -/
namespace QuaternionComplexity

def Red3 (x : ℚ) (n : ℤ) := ∃ a b : ℤ, (1+3*(b : ℚ))*x = (n : ℚ) + 3*(a : ℚ)

namespace Red3

variable {x y : ℚ} {n m : ℤ}

theorem mul (h : Red3 x n) (k : Red3 y m) : Red3 (x*y) (n*m) := by
  obtain ⟨a,b,he⟩ := h
  obtain ⟨c,d,hf⟩ := k
  refine ⟨n*c+m*a+3*a*c,b+d+3*b*d,?_⟩
  push_cast
  linear_combination ((1 + 3*(d : ℚ))*y) * he + ((n : ℚ) + 3*(a : ℚ)) * hf

theorem add (h : Red3 x n) (k : Red3 y m) : Red3 (x+y) (n+m) := by
  obtain ⟨a,b,he⟩ := h
  obtain ⟨c,d,hf⟩ := k
  refine ⟨a+n*d+3*a*d+c+m*b+3*b*c,b+d+3*b*d,?_⟩
  push_cast
  linear_combination (1 + 3*(d : ℚ)) * he + (1 + 3*(b : ℚ)) * hf

theorem absurd (h : Red3 x 3) (k : Red3 x 1) : False := by
  obtain ⟨a,b,he⟩ := h
  obtain ⟨c,d,hf⟩ := k
  have e : (3 : ℤ) * (c+b+3*c*b-a-3*d-3*a*d) = 2 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    linear_combination (1 + 3*(d : ℚ)) * he - (1 + 3*(b : ℚ)) * hf
  omega

end Red3

theorem Scale.red3 {x : ℚ} (h : Scale x) : Red3 (x^2) 1 := by
  induction h with
  | weight w =>
    cases w
    · exact ⟨0,0,by norm_num [Weight.act]⟩
    · exact ⟨0,0,by norm_num [Weight.act]⟩
    · exact ⟨1,0,by norm_num [Weight.act]⟩
    · exact ⟨1,0,by norm_num [Weight.act]⟩
    · exact ⟨0,1,by norm_num [Weight.act]⟩
    exact ⟨0,1,by norm_num [Weight.act]⟩
  | mul _ _ a b => rw [mul_pow]; exact a.mul b

namespace H

theorem Mix.square8 {a b h : V} (m : Mix a b h) (he : pairing a b = 0) :
    ∃ x y : ℚ, Scale x ∧ Scale y ∧ pairing h h = x^2 * pairing a a + y^2 * pairing b b := by
  obtain ⟨x,y,hx,hy,rfl⟩ := m.eqn
  refine ⟨x,y,hx,hy,?_⟩
  simp only [pairing_add_left,pairing_smul_left,pairing_add_right,pairing_smul_right,he,H.flip he]
  ring

theorem Mix.red3 {a b h : V} {n m : ℤ} (e : Mix a b h) (he : pairing a b = 0)
    (ha : Red3 (pairing a a) n) (hb : Red3 (pairing b b) m) : Red3 (pairing h h) (n+m) := by
  obtain ⟨x,y,hx,hy,hh⟩ := e.square8 he
  rw [hh]
  simpa only [one_mul] using (hx.red3.mul ha).add (hy.red3.mul hb)

theorem Edge8.mod3 {d : Decomp 8} {B : Bank d 6} {p s u v : V}
    (h : Edge8 B p s u v) (sp : pairing s p = 0)
    (hr : Reflected p s u v) (uv : pairing u v = 0)
    (hu : Red3 (pairing u u) 3) (hv : Red3 (pairing v v) 1) : False := by
  obtain ⟨a,b,ha,hb,he⟩ := h.mix.eqn
  have eq := h.equal_norm sp hr uv he
  have bad := ha.red3.mul hu
  rw [eq,one_mul] at bad
  exact bad.absurd (hb.red3.mul hv)

end H
end QuaternionComplexity
