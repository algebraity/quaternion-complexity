import QuaternionComplexity.Rank

/-! Tensor rank counts products of arbitrary linear forms. In coordinates,
the coefficients of these forms give exactly the data in `Formula`. -/
namespace QuaternionComplexity

section
variable (R : Type*) [CommRing R]
  {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [Module R X] [Module R Y] [Module R Z]

/-- A sum of `n` simple tensors representing `f`, with no restriction on
the coefficients of the linear forms or the output vectors. -/
def HasTensorDecomposition (f : X → Y → Z) (n : ℕ) : Prop :=
  ∃ (a : Fin n → X →ₗ[R] R) (b : Fin n → Y →ₗ[R] R) (c : Fin n → Z),
    ∀ x y, f x y = ∑ t, (a t x * b t y) • c t

/-- The least possible length of a decomposition of `f` is `r`. -/
abbrev HasTensorRank (f : X → Y → Z) (r : ℕ) : Prop :=
  IsLeast {n | HasTensorDecomposition R f n} r
end

section
variable {R : Type*} [CommRing R] {n : ℕ}
  {X Y Z X' Y' Z' : Type*}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [AddCommGroup X'] [AddCommGroup Y'] [AddCommGroup Z']
  [Module R X] [Module R Y] [Module R Z]
  [Module R X'] [Module R Y'] [Module R Z']
  {f : X → Y → Z} {g : X' → Y' → Z'}

/-- Zero terms allow a decomposition to be padded to any longer length. -/
theorem HasTensorDecomposition.mono {m : ℕ} (h : HasTensorDecomposition R f n) (le : n ≤ m) :
    HasTensorDecomposition R f m := by
  induction le with
  | refl => exact h
  | step _ ih =>
    obtain ⟨a, b, c, e⟩ := ih
    refine ⟨Fin.cons 0 a, Fin.cons 0 b, Fin.cons 0 c, fun x y => ?_⟩
    simp [Fin.sum_univ_succ, e]

/-- An exact rank decides the existence of a decomposition at every length. -/
theorem HasTensorRank.decomposition_iff (h : HasTensorRank R f n) (m : ℕ) :
    HasTensorDecomposition R f m ↔ n ≤ m :=
  ⟨fun hm => h.2 hm, HasTensorDecomposition.mono h.1⟩

/-- A linear substitution in either input and a linear map on the output
preserve the length of the given decomposition, allowing zero terms. -/
theorem HasTensorDecomposition.map (h : HasTensorDecomposition R f n)
    (l : X' →ₗ[R] X) (r : Y' →ₗ[R] Y) (p : Z →ₗ[R] Z')
    (e : ∀ x y, p (f (l x) (r y)) = g x y) : HasTensorDecomposition R g n := by
  obtain ⟨a, b, c, h⟩ := h
  refine ⟨fun i => a i ∘ₗ l, fun i => b i ∘ₗ r, fun i => p (c i), fun x y => ?_⟩
  rw [← e, h, map_sum]
  simp only [map_smul, LinearMap.comp_apply]

/-- A change of coordinates preserves every attainable length. -/
theorem HasTensorDecomposition.iff_of_equiv
    (l : X ≃ₗ[R] X') (r : Y ≃ₗ[R] Y') (p : Z ≃ₗ[R] Z')
    (e : ∀ x y, p (f x y) = g (l x) (r y)) :
    HasTensorDecomposition R f n ↔ HasTensorDecomposition R g n := by
  constructor
  · intro h
    apply h.map l.symm.toLinearMap r.symm.toLinearMap p.toLinearMap
    intro x y
    simpa using e (l.symm x) (r.symm y)
  intro h
  apply h.map l.toLinearMap r.toLinearMap p.symm.toLinearMap
  intro x y
  exact p.symm_apply_eq.mpr (e x y).symm

/-- Transfer an exact rank from `g` to `f` using both directions at each length. -/
theorem HasTensorRank.of_iff (h : HasTensorRank R g n)
    (e : ∀ m, HasTensorDecomposition R f m ↔ HasTensorDecomposition R g m) :
    HasTensorRank R f n :=
  ⟨(e n).mpr h.1, fun m hm => h.2 ((e m).mp hm)⟩

theorem HasTensorRank.of_equiv (h : HasTensorRank R g n)
    (l : X ≃ₗ[R] X') (r : Y ≃ₗ[R] Y') (p : Z ≃ₗ[R] Z')
    (e : ∀ x y, p (f x y) = g (l x) (r y)) : HasTensorRank R f n :=
  h.of_iff fun _ => HasTensorDecomposition.iff_of_equiv l r p e
end

section
variable {F : Type*} [Field F] {I J D n : ℕ} {f : Vec I F → Vec J F → Vec D F}

private theorem form_apply (φ : Vec I F →ₗ[F] F) (v : Vec I F) :
    pairing (fun i => φ (axis i)) v = φ v := by
  have h := LinearMap.pi_apply_eq_sum_univ φ v
  simp only [smul_eq_mul] at h
  refine Eq.trans ?_ h.symm
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Read the coefficient vectors of a formula as linear forms. -/
theorem HasTensorDecomposition.of_formula (d : Formula f n) : HasTensorDecomposition F f n := by
  refine ⟨fun i => innerLin (d.a i), fun i => innerLin (d.b i), d.c, fun x y => ?_⟩
  funext k
  rw [Finset.sum_apply]
  exact (d.eval x y k).symm

/-- Evaluate arbitrary linear forms on the coordinate axes. -/
theorem HasTensorDecomposition.formula (h : HasTensorDecomposition F f n) :
    Nonempty (Formula f n) := by
  obtain ⟨a, b, c, h⟩ := h
  refine ⟨⟨fun t i => a t (axis i), fun t i => b t (axis i), c, fun x y k => ?_⟩⟩
  simp only [form_apply, h, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem hasTensorDecomposition_iff_formula :
    HasTensorDecomposition F f n ↔ Nonempty (Formula f n) :=
  ⟨HasTensorDecomposition.formula, fun ⟨d⟩ => .of_formula d⟩

/-- Combine an explicit formula with a lower bound against all formulas. -/
theorem HasTensorRank.of_formula (d : Formula f n)
    (lower : ∀ {m}, Formula f m → n ≤ m) : HasTensorRank F f n := by
  refine ⟨.of_formula d, fun _ h => ?_⟩
  obtain ⟨u⟩ := HasTensorDecomposition.formula h
  exact lower u

theorem HasTensorRank.formula_iff (h : HasTensorRank F f n) (m : ℕ) :
    Nonempty (Formula f m) ↔ n ≤ m :=
  hasTensorDecomposition_iff_formula.symm.trans (h.decomposition_iff m)
end

end QuaternionComplexity
