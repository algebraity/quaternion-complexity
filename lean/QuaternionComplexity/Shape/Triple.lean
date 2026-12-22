import QuaternionComplexity.Shape.Orbit

/-! When a gate uses three distinct ports, its reduction is a linear
dependence with no coefficient zero. Any two ports determine the
third up to the choice of a sign on projective directions. -/
namespace QuaternionComplexity.Shape
open Imag Finset

variable {N : ℕ} {x y z : W} {f : Fin N → W} {i j k : Fin N}

def Link (x y z : W) := ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ z = a • x + b • y

theorem Link.flip (h : Link x y z) : Link y x z := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  exact ⟨b,a,hb,ha,by rw [add_comm,he]⟩

theorem Link.turn (h : Link x y z) : Link y z x := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  refine ⟨-(a⁻¹*b),a⁻¹,neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero ha) hb),inv_ne_zero ha,?_⟩
  rw [smul_add,inv_smul_smul₀ ha,neg_smul,mul_smul,add_left_comm,neg_add_cancel,add_zero]

theorem Gate.link (h : Gate f {i,j,k}) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Link (f i) (f j) (f k) := by
  obtain ⟨p,q,r,he,_,_,hh⟩ := h
  change Link (f p) (f q) (f r) at hh
  have h₀ : i ∈ ({p,q,r} : Mask N) := by rw [← he];simp
  have h₁ : j ∈ ({p,q,r} : Mask N) := by rw [← he];simp
  have h₂ : k ∈ ({p,q,r} : Mask N) := by rw [← he];simp
  simp only [mem_insert,mem_singleton] at h₀ h₁ h₂
  rcases h₀ with rfl|rfl|rfl <;> rcases h₁ with rfl|rfl|rfl <;>
    rcases h₂ with rfl|rfl|rfl <;>
    first | contradiction | exact hh | exact hh.turn | exact hh.turn.turn |
      exact hh.flip | exact hh.turn.flip | exact hh.turn.turn.flip

theorem Link.value (h : Link x y z) :
    ∃ b, label z = join4 (label x) (label y) b := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  obtain ⟨c,hc,hx⟩ := canon_smul (.inr rfl) x
  obtain ⟨d,hd,hy⟩ := canon_smul (.inr rfl) y
  have hn : (a*c)⁻¹ * (b*d) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (mul_ne_zero ha hc)) (mul_ne_zero hb hd)
  have he : label (a • x + b • y) =
      label (pt 4 (label x) + ((a*c)⁻¹*(b*d)) • pt 4 (label y)) := by
    nth_rw 1 [hx]
    nth_rw 1 [hy]
    rw [smul_smul,smul_smul,← label_smul (.inr rfl) (inv_ne_zero (mul_ne_zero ha hc)),
      smul_add,inv_smul_smul₀ (mul_ne_zero ha hc),smul_smul]
  have hj := exact4 _ _ (canonical (.inr rfl) x).1 (canonical (.inr rfl) y).1
  rcases (show ∀ u : K, u ≠ 0 → u = 1 ∨ u = -1 by decide) _ hn with h|h
  · exact ⟨true,by rw [hj,he,h,one_smul];rfl⟩
  exact ⟨false,by rw [hj,he,h,neg_one_smul];rfl⟩

end QuaternionComplexity.Shape
