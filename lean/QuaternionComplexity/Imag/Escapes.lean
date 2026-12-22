import QuaternionComplexity.Imag.Shape
import QuaternionComplexity.Imag.Slopes

/-! Lift the marked zeros and evaluate the seven required slices of
the multiplication tensor over the rationals. -/
namespace QuaternionComplexity.Imag

variable {l r q m g R : ℕ} {d : D 7} {e : Reduced d} {f : Marks}

def cut (A : Fin 7 → Vec m ℚ) (σ : Order) (i : Fin m) (b : ℚ) : Row :=
  fun t => b * A (σ t) i

theorem Sparse.pattern {A : Fin 7 → Vec m ℚ} {B : Fin 7 → Vec m K} {σ : Order}
    {a : Fin 7 → ℕ} {i j k : Fin m} {p q : Fin 7} (h : Sparse m a i j k p q)
    (sm : Small m) (s : Supply A g) (hg : g ≤ 2) (r : ∀ i, Reduce (A i) (B i))
    (c : ∀ t, label (B (σ t)) = a t) (b u v : ℚ) :
    Pattern p q (cut A σ i b) (cut A σ j u) (cut A σ k v) := by
  obtain ⟨mix,⟨h₁,h₂,h₃,h₄⟩,⟨h₅,h₆,h₇,h₈⟩,⟨h₉,h₁₀,h₁₁,h₁₂⟩⟩ := h
  have off {t l} (hx : pt m (a t) l = 0) (b : ℚ) : cut A σ l b t = 0 :=
    mul_eq_zero_of_right b (lift_support sm s hg r c mix t l hx)
  exact ⟨⟨off h₁ _,off h₂ _,off h₃ _,off h₄ _⟩,
    ⟨off h₅ _,off h₆ _,off h₇ _,off h₈ _⟩,⟨off h₉ _,off h₁₀ _,off h₁₁ _,off h₁₂ _⟩⟩

theorem reorder {A : Fin 7 → Vec m ℚ} (s : Supply A g) (σ : Order) :
    Supply (A ∘ σ) g := by
  obtain ⟨S,p,h⟩ := s
  exact ⟨S,p,fun t => h _⟩

theorem left_slice (d : D 7) (σ : Order) (i j : Fin 3) (b : ℚ) :
    entrySum (d.c ∘ σ) (cut d.a σ i 1) (cut d.b σ j b) =
      b • imagProduct (axis i) (axis j) := by
  funext l
  rw [Pi.smul_apply,smul_eq_mul,← d.coeff,Finset.mul_sum]
  conv_rhs => rw [← Equiv.sum_comp σ]
  apply Finset.sum_congr rfl
  intro t _
  simp only [cut,Function.comp_apply]
  ring

theorem right_slice (d : D 7) (σ : Order) (i : Fin 3) (j : Fin 4) (b : ℚ) :
    entrySum (d.b ∘ σ) (cut d.a σ i 1) (cut d.c σ j b) =
      fun t => b * imagProduct (axis i) (axis t) j := by
  funext l
  rw [← d.coeff,Finset.mul_sum]
  conv_rhs => rw [← Equiv.sum_comp σ]
  apply Finset.sum_congr rfl
  intro t _
  simp only [cut,Function.comp_apply]
  ring

theorem exclude7223 (s : Stages d l r q) (hl : l ≤ 2) (hr : r ≤ 2) (hq : q ≤ 3)
    (c : e.Complete R) (h : Certified R f) (shape : Shape7223 f) : False := by
  obtain ⟨σ,ha,hb,_⟩ := h.order c
  have X := shape.1.pattern (.inl rfl) s.left hl e.left ha 1 1 1
  have Y := shape.2.pattern (.inl rfl) s.right hr e.right hb (-1) (-1) (-1)
  apply diagram_impossible (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide)
    X Y _ (reorder s.output σ) hq
  simp only [left_slice]
  norm_num [Diagram,imagProduct,hamilton,pureQ,axis]

theorem exclude7232 (s : Stages d l r q) (hl : l ≤ 2) (hr : r ≤ 3) (hq : q ≤ 2)
    (c : e.Complete R) (h : Certified R f) (shape : Shape7232 f) : False := by
  obtain ⟨σ,ha,_,hc⟩ := h.order c
  have X := shape.1.pattern (.inl rfl) s.left hl e.left ha 1 1 1
  have Y := shape.2.pattern (.inr rfl) s.output hq e.out hc 1 (-1) (-1)
  apply diagram_impossible (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide)
    X Y _ (reorder s.right σ) hr
  simp only [right_slice]
  norm_num [Diagram,imagProduct,hamilton,pureQ,axis]

end QuaternionComplexity.Imag
