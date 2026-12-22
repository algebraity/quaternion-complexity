import QuaternionComplexity.Maps

/-! Linear expansions and descent. Adapted from StudioPentarnion.DyadicRank
with independent input and output dimensions and no assumption on rank. -/
namespace QuaternionComplexity
variable {F : Type*} [Field F] {I J D l r p o m n : ℕ}

private theorem Weight.scalar (a : Weight) (x : F) :
    a.act x = x * a.act (1 : F) := by
  cases a <;> simp [Weight.act] <;> ring

theorem Stage.linear (s : Stage n m) (x : Fin n → F) (k : Fin m) :
    s.run x k = ∑ i, x i * s.run (axis i) k := by
  induction s with
  | axes => simp [Stage.run, axis]
  | gate prev a i b j ih =>
    cases k using Fin.cases with
    | succ k => simpa only [Stage.run, Fin.cons_succ] using ih k
    | zero =>
      simp only [Stage.run, Fin.cons_zero]
      rw [a.scalar, b.scalar, ih i, ih j, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [a.scalar (prev.run (axis z) i), b.scalar (prev.run (axis z) j)]
      ring

theorem Circuit.expand_linear (c : Circuit I J D l r p o) (t : Fin p → F) (k : Fin D) :
    c.expand t k = ∑ i, t i * c.expand (axis i) k := by
  simp only [Circuit.expand]
  cases (c.ports k).1 <;> simp [c.output.linear t, Finset.sum_neg_distrib]


variable [CharZero F]

private theorem Weight.cast (a : Weight) (x : ℚ) :
    ((a.act x : ℚ) : F) = a.act (x : F) := by
  cases a <;> simp [Weight.act]

private theorem Stage.cast (s : Stage n m) (x : Fin n → ℚ) (k : Fin m) :
    ((s.run x k : ℚ) : F) = s.run (fun i => (x i : F)) k := by
  induction s with
  | axes => rfl
  | gate prev a i b j ih =>
    cases k using Fin.cases with
    | succ k => simpa only [Stage.run, Fin.cons_succ] using ih k
    | zero =>
      simp only [Stage.run, Fin.cons_zero, Rat.cast_add,
        Weight.cast, ih]

private theorem Circuit.cast_expand (c : Circuit I J D l r p o) (t : Fin p → ℚ) (k : Fin D) :
    ((c.expand t k : ℚ) : F) = c.expand (fun i => (t i : F)) k := by
  simp only [Circuit.expand]
  cases (c.ports k).1 <;> simp [Stage.cast]

theorem Circuit.cast_run (c : Circuit I J D l r p o) (x : Vec I ℚ) (y : Vec J ℚ) (k : Fin D) :
    ((c.run x y k : ℚ) : F) = c.run (fun i => (x i : F)) (fun i => (y i : F)) k := by
  simp only [Circuit.run, Circuit.cast_expand, Rat.cast_mul, Stage.cast]


theorem Circuit.descend (c : Circuit I J D l r p o) {f : Vec I F → Vec J F → Vec D F}
    {f₀ : Vec I ℚ → Vec J ℚ → Vec D ℚ} (h : ∀ x y, c.run x y = f x y)
    (h₀ : ∀ (x : Vec I ℚ) (y : Vec J ℚ) k,
      (f₀ x y k : F) = f (fun i => (x i : F)) (fun j => (y j : F)) k) :
    ∀ x y, c.run x y = f₀ x y := by
  intro x y
  funext k
  apply Rat.cast_injective (α := F)
  rw [c.cast_run, h, h₀]

theorem Circuit.hamilton_rat (c : Circuit 4 4 4 l r p o)
    (h : ∀ x y : Vec 4 F, c.run x y = hamilton x y) :
    ∀ x y : Vec 4 ℚ, c.run x y = hamilton x y := by
  apply c.descend h
  intro x y k
  fin_cases k <;> simp [hamilton]

end QuaternionComplexity
