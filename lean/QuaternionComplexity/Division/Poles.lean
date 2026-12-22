import QuaternionComplexity.Division.Substitution
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! Pole counts. Let `T` be the real subspace of elements of valuation at most one for a
valuation on the field of rational functions, and let `A` be a subspace of `T` whose nonzero
elements are units of valuation one. A product of elements of `T` stays in `T`, and so does a
quotient by a nonzero element of `A`. So if the outputs are linearly independent modulo `T`, the
program has one product or division for each output whose value leaves `T`. If moreover all
values start in `A`, the first value outside `T` must be preceded by a product or division
whose value leaves `A`. This is the pole-count lemma.

The valuation used for the quaternion inverse is the order of vanishing, along a line in a
direction `d`, at the two conjugate points where the line meets the quadric `∑ xₘ² = 0`. It is
the valuation of the irreducible quadratic `∑ (xₘ + t dₘ)²` in the substituted variable `t`. -/
namespace QuaternionComplexity

noncomputable section

/-! ### Sums of squares of rational functions -/

/-- A sum of squares of real rational functions vanishes only if every term vanishes. -/
theorem sum_sq_eq_zero {n k : ℕ} (f : Fin k → RatFun n ℝ) (h : ∑ i, f i ^ 2 = 0) (i : Fin k) :
    f i = 0 := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (MvPolynomial (Fin n) ℝ)) f
  choose p hp using hb
  have hb0 : algebraMap _ (RatFun n ℝ) (b : MvPolynomial (Fin n) ℝ) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero b.2)
  have hsum : ∑ j, p j ^ 2 = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin n) ℝ) (RatFun n ℝ)
    simp only [map_sum, map_pow, hp, Algebra.smul_def, mul_pow, ← Finset.mul_sum, h, mul_zero,
      map_zero]
  have hpi : p i = 0 := by
    apply MvPolynomial.funext
    intro z
    have hz : ∑ j, (MvPolynomial.eval z (p j)) ^ 2 = 0 := by
      simpa [map_sum, map_pow] using congrArg (MvPolynomial.eval z) hsum
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hz i
      (Finset.mem_univ _)
    simpa using this
  have := hp i
  rw [hpi, map_zero, Algebra.smul_def] at this
  exact (mul_eq_zero.mp this.symm).resolve_left hb0

/-- The variables are linearly independent over the reals. -/
theorem vars_linearIndependent {n : ℕ} (c : Fin n → ℝ) (h : ∑ m, c m • vars n ℝ m = 0)
    (m : Fin n) : c m = 0 := by
  have hp : ∑ i, MvPolynomial.C (c i) * MvPolynomial.X i = (0 : MvPolynomial (Fin n) ℝ) := by
    apply IsFractionRing.injective (MvPolynomial (Fin n) ℝ) (RatFun n ℝ)
    simpa [map_sum, Algebra.smul_def, vars, MvPolynomial.algebraMap_eq,
      IsScalarTower.algebraMap_apply ℝ (MvPolynomial (Fin n) ℝ) (RatFun n ℝ)] using h
  have := congrArg (MvPolynomial.eval (Pi.single m 1)) hp
  simpa [Pi.single_apply] using this

/-! ### The pole budget -/

section Abstract

variable {K : Type*} [Field K] [Algebra ℝ K]

/-- A pole budget of `k` for the set of values `V`, relative to subspaces `A ≤ T`: there are a
finite set `B` and a flag `e ≤ 1` with `|B| + e ≤ k`, such that `V` lies in `T + span B`, and
`V` lies in `A` unless the flag is set. -/
def PoleBudget (T A : Submodule ℝ K) (V : Set K) (k : ℕ) : Prop :=
  ∃ B : Finset K, ∃ e : ℕ, e ≤ 1 ∧ B.card + e ≤ k ∧
    V ⊆ ((T ⊔ Submodule.span ℝ (B : Set K) : Submodule ℝ K) : Set K) ∧ (e = 0 → V ⊆ A)

variable {T A : Submodule ℝ K}

theorem PoleBudget.of_subset (hAT : A ≤ T) {V : Set K} (hV : V ⊆ A) : PoleBudget T A V 0 :=
  ⟨∅, 0, zero_le_one, le_rfl, fun _ hv => Submodule.mem_sup_left (hAT (hV hv)),
    fun _ => hV⟩

theorem PoleBudget.gate {V : Set K} {k : ℕ} (h : PoleBudget T A V k) {w : K}
    (hw : GateStep V w) : PoleBudget T A (insert w V) k := by
  obtain ⟨B, e, he, hk, hV, hA⟩ := h
  obtain ⟨y, hy, z, hz, α, β, rfl⟩ := hw
  refine ⟨B, e, he, hk, Set.insert_subset_iff.mpr ⟨?_, hV⟩, fun h0 =>
    Set.insert_subset_iff.mpr ⟨?_, hA h0⟩⟩
  · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hV hy)) (Submodule.smul_mem _ _ (hV hz))
  · exact A.add_mem (A.smul_mem _ (hA h0 hy)) (A.smul_mem _ (hA h0 hz))

/-- A product or quotient raises the pole budget by at most one. The hypotheses say that `T` is
closed under products, and under quotients by nonzero elements of `A`. -/
theorem PoleBudget.nonscalar (hAT : A ≤ T) (hone : (1 : K) ∈ A)
    (hmul : ∀ y z, y ∈ T → z ∈ T → y * z ∈ T)
    (hdiv : ∀ y z, y ∈ T → z ∈ A → z ≠ 0 → y / z ∈ T)
    {V : Set K} {k : ℕ} (h : PoleBudget T A V k) {w : K} (hw : NonscalarStep V w) :
    PoleBudget T A (insert w V) (k + 1) := by
  classical
  obtain ⟨B, e, he, hk, hV, hA⟩ := h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl | rfl
  · have hVA := hA rfl
    obtain ⟨y, hy, z, hz, hyz⟩ := hw
    have hyA : y ∈ A := by
      rcases hy with rfl | hy
      · exact hone
      · exact hVA hy
    have hwT : w ∈ T := by
      rcases hyz with rfl | ⟨hz0, rfl⟩
      · exact hmul _ _ (hAT hyA) (hAT (hVA hz))
      · exact hdiv _ _ (hAT hyA) (hVA hz) hz0
    exact ⟨B, 1, le_rfl, by omega,
      Set.insert_subset_iff.mpr ⟨Submodule.mem_sup_left hwT, hV⟩, fun h => absurd h one_ne_zero⟩
  · refine ⟨insert w B, 1, le_rfl, ?_, Set.insert_subset_iff.mpr ⟨?_, ?_⟩,
      fun h => absurd h one_ne_zero⟩
    · have := Finset.card_insert_le w B
      omega
    · exact Submodule.mem_sup_right (Submodule.subset_span (by simp))
    · refine hV.trans (SetLike.coe_subset_coe.mpr (sup_le_sup_left (Submodule.span_mono ?_) _))
      exact Finset.coe_subset.mpr (Finset.subset_insert w B)

/-- The pole count. If `r` outputs, each a value or the negative of a value, are linearly
independent modulo `T`, and one of them lies outside `T`, then the budget is at least
`r + 1`. -/
theorem PoleBudget.final (hAT : A ≤ T) {V : Set K} {k r : ℕ} (h : PoleBudget T A V k)
    (o : Fin r → K) (ho : ∀ i, o i ∈ V ∨ -o i ∈ V)
    (hli : LinearIndependent ℝ (fun i => T.mkQ (o i))) (hout : ∃ i, o i ∉ T) : r + 1 ≤ k := by
  classical
  obtain ⟨B, e, he, hk, hV, hA⟩ := h
  have hmem : ∀ i, o i ∈ (T ⊔ Submodule.span ℝ (B : Set K) : Submodule ℝ K) := by
    intro i
    rcases ho i with h | h
    · exact hV h
    · simpa using Submodule.neg_mem _ (hV h)
  have hspan : Set.range (fun i => T.mkQ (o i)) ≤
      Submodule.span ℝ ((B.image T.mkQ : Finset (K ⧸ T)) : Set (K ⧸ T)) := by
    rintro _ ⟨i, rfl⟩
    have := Submodule.mem_map_of_mem (f := T.mkQ) (hmem i)
    rwa [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, Submodule.map_span,
      ← Finset.coe_image] at this
  have hcard := linearIndependent_le_span' _ hli _ hspan
  simp only [Cardinal.mk_fintype, Fintype.card_fin, Finset.coe_sort_coe, Fintype.card_coe,
    Nat.cast_le] at hcard
  have hcardB := B.card_image_le (f := T.mkQ)
  have he1 : e = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with h0 | h1
    · obtain ⟨i, hi⟩ := hout
      exfalso
      rcases ho i with h | h
      · exact hi (hAT (hA h0 h))
      · exact hi (by simpa using T.neg_mem (hAT (hA h0 h)))
    · exact h1
  omega

end Abstract

/-! ### The valuation along a line -/

section Line

variable {n : ℕ}

/-- A direction is good if it is nonzero and not parallel to the vector of variables. -/
def Good (d : Fin n → RatFun n ℝ) : Prop :=
  d ≠ 0 ∧ ∀ r : RatFun n ℝ, ∃ m, vars n ℝ m + r * d m ≠ 0

/-- The polynomial `∑ xₘ²`. -/
def sqPoly (n : ℕ) : MvPolynomial (Fin n) ℝ := ∑ m, MvPolynomial.X m ^ 2

/-- The quadratic `∑ (xₘ + t dₘ)²` in `t`. -/
def lineQuad (d : Fin n → RatFun n ℝ) : Polynomial (RatFun n ℝ) := shiftPoly d (sqPoly n)

theorem lineQuad_eq (d : Fin n → RatFun n ℝ) :
    lineQuad d = Polynomial.C (∑ m, d m ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (∑ m, 2 * vars n ℝ m * d m) * Polynomial.X +
        Polynomial.C (∑ m, vars n ℝ m ^ 2) := by
  have hterm : ∀ m, (Polynomial.C (vars n ℝ m) + Polynomial.C (d m) * Polynomial.X) ^ 2 =
      Polynomial.C (d m ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (2 * vars n ℝ m * d m) * Polynomial.X + Polynomial.C (vars n ℝ m ^ 2) := by
    intro m
    simp only [map_pow, map_mul, map_ofNat]
    ring
  simp only [lineQuad, sqPoly, map_sum, map_pow, shiftPoly_X, hterm, Finset.sum_add_distrib,
    ← Finset.sum_mul, map_sum]

theorem lineQuad_natDegree {d : Fin n → RatFun n ℝ} (hd : d ≠ 0) :
    (lineQuad d).natDegree = 2 := by
  have hs : ∑ m, d m ^ 2 ≠ 0 := by
    intro h
    exact hd (funext fun m => sum_sq_eq_zero d h m)
  rw [lineQuad_eq, Polynomial.natDegree_eq_of_degree_eq_some (Polynomial.degree_quadratic hs)]

theorem lineQuad_irreducible {d : Fin n → RatFun n ℝ} (hd : Good d) :
    Irreducible (lineQuad d) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [lineQuad_natDegree hd.1]; decide
  · intro r hr
    obtain ⟨m, hm⟩ := hd.2 r
    have h0 : ∑ i, (vars n ℝ i + r * d i) ^ 2 = 0 := by
      have := hr
      simp only [Polynomial.IsRoot, lineQuad, sqPoly, map_sum, map_pow, shiftPoly_X,
        Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X] at this
      simpa [mul_comm] using this
    exact hm (sum_sq_eq_zero (fun i => vars n ℝ i + r * d i) h0 m)

theorem lineQuad_ne_zero {d : Fin n → RatFun n ℝ} (hd : d ≠ 0) : lineQuad d ≠ 0 := by
  intro h
  have := lineQuad_natDegree hd
  rw [h, Polynomial.natDegree_zero] at this
  exact absurd this (by decide)

/-- The prime of the polynomial ring in `t` generated by `∑ (xₘ + t dₘ)²`. -/
def linePlace {d : Fin n → RatFun n ℝ} (hd : Good d) :
    IsDedekindDomain.HeightOneSpectrum (Polynomial (RatFun n ℝ)) where
  asIdeal := Ideal.span {lineQuad d}
  isPrime := (Ideal.span_singleton_prime (lineQuad_ne_zero hd.1)).mpr
    (lineQuad_irreducible hd).prime
  ne_bot := by simpa using lineQuad_ne_zero hd.1

/-- The valuation along the line in direction `d`. -/
def lineVal {d : Fin n → RatFun n ℝ} (hd : Good d) : Valuation (RatFun n ℝ) (WithZero (Multiplicative ℤ)) :=
  ((linePlace hd).valuation (RatFunc (RatFun n ℝ))).comap (sigma d)

theorem lineVal_poly {d : Fin n → RatFun n ℝ} (hd : Good d) (q : Polynomial (RatFun n ℝ))
    {f : RatFun n ℝ} (hf : sigma d f = algebraMap _ _ q) : lineVal hd f ≤ 1 := by
  simp only [lineVal, Valuation.comap_apply, hf]
  exact (linePlace hd).valuation_le_one _

theorem lineVal_poly_eq_one {d : Fin n → RatFun n ℝ} (hd : Good d) (q : Polynomial (RatFun n ℝ))
    (hq : q ≠ 0) (hdeg : q.natDegree ≤ 1) {f : RatFun n ℝ} (hf : sigma d f = algebraMap _ _ q) :
    lineVal hd f = 1 := by
  simp only [lineVal, Valuation.comap_apply, hf]
  rw [IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro hmem
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hmem
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu; exact hq hu.symm
  have := Polynomial.natDegree_mul hu0 (lineQuad_ne_zero hd.1)
  rw [hu, lineQuad_natDegree hd.1] at this
  omega

/-- The real subspace of rational functions of valuation at most one along the line. -/
def lineInt {d : Fin n → RatFun n ℝ} (hd : Good d) : Submodule ℝ (RatFun n ℝ) where
  carrier := {f | lineVal hd f ≤ 1}
  add_mem' := fun ha hb => ((lineVal hd).map_add _ _).trans (max_le ha hb)
  zero_mem' := by simp
  smul_mem' := fun r f hf => by
    show lineVal hd (r • f) ≤ 1
    simp only [Algebra.smul_def, map_mul]
    refine mul_le_one' ?_ hf
    refine lineVal_poly hd (Polynomial.C (algebraMap ℝ (RatFun n ℝ) r)) ?_
    rw [sigma_algebraMap_base, RatFunc.algebraMap_C]

/-- The real subspace of rational functions that are affine along `d`. -/
def lineAff (d : Fin n → RatFun n ℝ) : Submodule ℝ (RatFun n ℝ) where
  carrier := {f | IsAffine d f}
  add_mem' := by
    rintro f f' ⟨e, he⟩ ⟨e', he'⟩
    exact ⟨e + e', by simp only [map_add, he, he']; ring⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro r f ⟨e, he⟩
    refine ⟨algebraMap ℝ (RatFun n ℝ) r * e, ?_⟩
    simp only [Algebra.smul_def, map_mul, he, sigma_algebraMap_base]
    ring

theorem isAffine_poly {d : Fin n → RatFun n ℝ} {f : RatFun n ℝ} (h : IsAffine d f) :
    ∃ e, sigma d f = algebraMap _ (RatFunc (RatFun n ℝ)) (Polynomial.C f + Polynomial.C e * Polynomial.X) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, by rw [he, map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_C,
    RatFunc.algebraMap_X]⟩

theorem lineAff_le_lineInt {d : Fin n → RatFun n ℝ} (hd : Good d) : lineAff d ≤ lineInt hd := by
  intro f hf
  obtain ⟨e, he⟩ := isAffine_poly hf
  exact lineVal_poly hd _ he

theorem lineVal_aff {d : Fin n → RatFun n ℝ} (hd : Good d) {f : RatFun n ℝ} (hf : IsAffine d f)
    (hf0 : f ≠ 0) : lineVal hd f = 1 := by
  obtain ⟨e, he⟩ := isAffine_poly hf
  refine lineVal_poly_eq_one hd _ ?_ ?_ he
  · intro h
    have := congrArg (Polynomial.coeff · 0) h
    simp at this
    exact hf0 this
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le

theorem lineVal_sq_lt_one {d : Fin n → RatFun n ℝ} (hd : Good d) :
    lineVal hd (∑ m, vars n ℝ m ^ 2) < 1 := by
  have : ∑ m, vars n ℝ m ^ 2 = algebraMap _ (RatFun n ℝ) (sqPoly n) := by
    simp [sqPoly, vars, map_sum, map_pow]
  simp only [lineVal, Valuation.comap_apply, this, sigma_algebraMap]
  rw [IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
  exact Ideal.subset_span rfl

theorem lineInt_mul {d : Fin n → RatFun n ℝ} (hd : Good d) (y z : RatFun n ℝ)
    (hy : y ∈ lineInt hd) (hz : z ∈ lineInt hd) : y * z ∈ lineInt hd := by
  show lineVal hd (y * z) ≤ 1
  rw [map_mul]
  exact mul_le_one' hy hz

theorem lineInt_div {d : Fin n → RatFun n ℝ} (hd : Good d) (y z : RatFun n ℝ)
    (hy : y ∈ lineInt hd) (hz : z ∈ lineAff d) (hz0 : z ≠ 0) : y / z ∈ lineInt hd := by
  show lineVal hd (y / z) ≤ 1
  rw [map_div₀, lineVal_aff hd hz hz0, div_one]
  exact hy

theorem one_mem_lineAff (d : Fin n → RatFun n ℝ) : (1 : RatFun n ℝ) ∈ lineAff d :=
  ⟨0, by simp⟩

end Line

end

end QuaternionComplexity
