import QuaternionComplexity.Hom.Data
import QuaternionComplexity.Hom.Walsh

/-! A small supply of linear directions also gives a small supply
of diagonal products. The only non-coordinate direction available
before the second extra gate has support at most two. -/
namespace QuaternionComplexity.Hom
open Imag Finset

def narrow : Finset ℕ := {0,1,3,9,27,2,4,6,8,10,12,18,24,26,28,30,36}

variable {x y u v : W} {A : Finset ℕ}

theorem zero4 : label (0 : W) = 0 := by decide
theorem zero_in : label (0 : W) ∈ axes := by decide

theorem axes_narrow : axes ⊆ narrow := by decide

theorem axis_form : ∀ z : W, label z ∈ axes → ∃ (i : Fin 4) (c : K), z = c • axis i := by
  decide +kernel

theorem plain_axis (x : W) {z : W} (hz : label z ∈ axes) : label (plain z x) ∈ axes := by
  obtain ⟨i,c,rfl⟩ := axis_form z hz
  have e : plain (c • axis i) x = (c * x i) • axis i := by
    funext j
    by_cases he : i = j <;> simp [plain,axis,he]
  rw [e]
  by_cases hn : c * x i = 0
  · rw [hn,zero_smul];exact zero_in
  rw [label_smul (.inr rfl) hn]
  exact axis_in i

theorem plain_swap (x y : W) : plain x y = plain y x := by
  funext i
  exact mul_comm _ _

theorem plain_label (h : label x = label y) (z : W) :
    label (plain x z) = label (plain y z) := by
  obtain ⟨a,ha,rfl⟩ := same_label (.inr rfl) h
  rw [show plain (a • y) z = a • plain y z by funext i;simp [plain,mul_assoc],
    label_smul (.inr rfl) ha]

theorem square_label (h : label x = label y) :
    label (plain x x) = label (plain y y) := by
  rw [plain_label h,plain_swap y x,plain_label h]

theorem point (i : ℕ) (hi : i ≤ 40) : label (pt 4 i) = i :=
  (show ∀ j : Fin 41, label (pt 4 j.val) = j.val by decide +kernel) ⟨i,Nat.lt_succ_of_le hi⟩

theorem two_axes (h : label u ∈ axes) (k : label v ∈ axes) : label (u+v) ∈ narrow := by
  have check : ∀ i ∈ axes, ∀ j ∈ axes, ∀ b, join4 i j b ∈ narrow := by decide +kernel
  obtain ⟨b,e⟩ := join_sign u v
  rw [e]
  exact check _ h _ k b

def dLabel (i j : ℕ) := label (plain (pt 4 i) (pt 4 j))

theorem dLabel_ok (x y : W) : dLabel (label x) (label y) = label (plain x y) := by
  have e (z : W) : label (pt 4 (label z)) = label z :=
    point _ (canonical (.inr rfl) z).1
  rw [dLabel,plain_label (e x),plain_swap,plain_label (e y),plain_swap]

set_option maxHeartbeats 4000000 in
theorem few_check : ∀ i ∈ narrow, ∀ j ∈ insert i axes, ∀ k ∈ insert i axes, ∀ b,
    let t := join4 j k b
    dLabel i t ∈ insert (dLabel i i) axes ∨ dLabel t t ∈ insert (dLabel i i) axes := by
  decide +kernel

theorem few (hx : label x ∈ narrow) (hu : label u ∈ insert (label x) axes)
    (hv : label v ∈ insert (label x) axes) :
    label (plain x (u+v)) ∈ insert (label (plain x x)) axes ∨
    label (plain (u+v) (u+v)) ∈ insert (label (plain x x)) axes := by
  obtain ⟨b,e⟩ := join_sign u v
  simpa only [← e,dLabel_ok] using few_check _ hx _ hu _ hv b

theorem Built.extend (h : Built A) (hu : label u ∈ A) (hv : label v ∈ A) (a b : K) :
    ∃ B, Built B ∧ A ⊆ B ∧ B.card ≤ A.card + 1 ∧ label (a • u + b • v) ∈ B := by
  have scaled {x : W} (hx : label x ∈ A) (c : K) : label (c • x) ∈ A := by
    by_cases e : c = 0
    · rw [e,zero_smul];exact h.axes_sub zero_in
    rw [label_smul (.inr rfl) e]
    exact hx
  exact ⟨_,h.insert_sum (scaled hu a) (scaled hv b),subset_insert _ _,card_insert_le ..,
    mem_insert_self _ _⟩

theorem Built.squares (h : Built A) (x : W) (i : Fin 4) (c : K) (hz : label (plain x x) ∈ A) :
    ∃ B, Built B ∧ A ⊆ B ∧ B.card ≤ A.card+1 ∧
      label (plain (c • axis i + x) (c • axis i + x)) ∈ B := by
  have e : plain (c • axis i + x) (c • axis i + x) =
      (c*c + 2*c*x i) • axis i + (1 : K) • plain x x := by
    funext j
    by_cases t : i = j
    · subst j
      simp [plain,axis]
      ring
    simp [plain,axis,t]
  rw [e]
  exact h.extend (h.axes_sub (axis_in i)) hz _ _

end QuaternionComplexity.Hom
