import QuaternionComplexity.Imag.Extraction

/-! Contract all nine input entries against a test matrix. A nonzero
target value has to hit a product. A test hitting just one product
also determines its output direction. -/
namespace QuaternionComplexity.Imag
open Finset

abbrev Probe := Vec 9 K

def outer (x y : U) : Probe :=
  ![x 0*y 0,x 0*y 1,x 0*y 2,x 1*y 0,x 1*y 1,x 1*y 2,x 2*y 0,x 2*y 1,x 2*y 2]

def target (w : Probe) : W := ![-w 0-w 4-w 8,w 5-w 7,w 6-w 2,w 1-w 3]

def index (x y : U) := 14 * label x + label y

theorem outer_scale (a b : K) (x y : U) :
    outer (a • x) (b • y) = (a*b) • outer x y := by
  funext i; fin_cases i <;> simp [outer] <;> ring

theorem contract (w : Probe) (x y : U) :
    pairing (outer x y) w = 0 ↔
      pairing (outer (pt 3 (label x)) (pt 3 (label y))) w = 0 := by
  obtain ⟨a,ha,hx⟩ := canon_smul (.inl rfl) x
  obtain ⟨b,hb,hy⟩ := canon_smul (.inl rfl) y
  conv_lhs => rw [hx,hy,outer_scale,pairing_smul_left]
  exact mul_eq_zero.trans (or_iff_right (mul_ne_zero ha hb))

variable {n : ℕ} {d : D n}

namespace Reduced

def pair (e : Reduced d) (t) := index (e.a t) (e.b t)

theorem pair_lt (e : Reduced d) (t) : e.pair t < 196 := by
  have h₁ : label (e.a t) ≤ 13 := (canonical (.inl rfl) _).1
  have h₂ : label (e.b t) ≤ 13 := (canonical (.inl rfl) _).1
  unfold pair index;omega

theorem left_label (e : Reduced d) (t) : e.pair t / 14 = label (e.a t) := by
  have h₂ : label (e.b t) ≤ 13 := (canonical (.inl rfl) _).1
  unfold pair index;omega

theorem right_label (e : Reduced d) (t) : e.pair t % 14 = label (e.b t) := by
  have h₂ : label (e.b t) ≤ 13 := (canonical (.inl rfl) _).1
  unfold pair index;omega

def value (e : Reduced d) (t) (w) := pairing (outer (e.a t) (e.b t)) w

set_option maxHeartbeats 800000 in
theorem test (e : Reduced d) (w : Probe) (k : Fin 4) :
    ∑ i, e.value i w * e.c i k = target w k := by
  have r (a b : Fin 3) (c : K) :
      ∑ i, (e.a i a * e.b i b * c) * e.c i k = imagProduct (axis a) (axis b) k * c := by
    rw [← e.coeff,Finset.sum_mul]
    exact sum_congr rfl (fun _ _ => mul_right_comm _ _ _)
  simp only [value,pairing,Fin.sum_univ_succ,outer,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Matrix.cons_val_fin_one,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,Finset.sum_add_distrib,
    add_mul]
  simp only [r]
  fin_cases k <;> norm_num [imagProduct,hamilton,pureQ,axis,target] <;> ring

theorem vanish (e : Reduced d) {w : Probe} (h : ∀ i, e.value i w = 0) : target w = 0 := by
  funext k;rw [← e.test];simp [h]

theorem hit (e : Reduced d) {w : Probe} (h : target w ≠ 0) : ∃ i, e.value i w ≠ 0 := by
  by_contra! he
  exact h (e.vanish he)

theorem column (e : Reduced d) {w : Probe} (h : target w ≠ 0) {i}
    (hi : ∀ j, e.value j w ≠ 0 → j = i) : label (target w) = label (e.c i) := by
  have he : target w = e.value i w • e.c i := by
    funext k
    rw [← e.test,sum_eq_single i]
    · rfl
    · intro j _ ne
      rw [show e.value j w = 0 from by_contra fun nz => ne (hi _ nz),zero_mul]
    simp
  have nz : e.value i w ≠ 0 := fun hz => h (by rw [he,hz,zero_smul])
  rw [he,label_smul (.inr rfl) nz]

end Reduced
end QuaternionComplexity.Imag
