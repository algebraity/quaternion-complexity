import QuaternionComplexity.Maps
import QuaternionComplexity.Division.Poles
import QuaternionComplexity.Division.Homogeneity

/-! The quaternion inverse `q⁻¹ = q̄ / |q|²` with divisions. Its least total cost is 11.

* The program computes `N = (a₀² + a₁²) + (a₂² + a₃²)` with four products and three gates, then
  the four quotients `aᵢ / N`. The signs of `-a₁ / N, -a₂ / N, -a₃ / N` are taken by the output
  ports. This gives `(p, g, D) = (4, 3, 4)`.
* Every program has at least three gates. The outputs are homogeneous only for weight vectors
  with equal entries, a space of dimension one in four.
* Every program has at least eight products and divisions. Build a tower from the operands of
  the products and divisions, as long as it has at most three members. While that lasts, every
  value is affine over the field of the tower. Once a fourth member would be needed, choose a
  good direction `d` for the tower of three, and switch to the pole budget for the valuation
  along `d`. Each output has a pole there, and the outputs are independent modulo the elements
  without poles. This forces four more products or divisions with poles, and one product or
  division before them whose value is no longer affine along `d`. -/
namespace QuaternionComplexity

noncomputable section

variable {F : Type*} [Field F]

/-- The quaternion inverse `q⁻¹ = q̄ / |q|²`. -/
def inverse (x : Vec 4 F) : Vec 4 F := fun k => conjQ x k / normSq x 0

/-! ### The program -/

/-- `N = (a₀² + a₁²) + (a₂² + a₃²)`, then `aᵢ / N` for each `i`. -/
def inv443 : DivProgram 4 4 4 3 4 where
  steps :=
    let s0 := DivNet.start (n := 4)
    let s1 := s0.mul 0 0
    let s2 := s1.mul 2 2
    let s3 := s2.mul 4 4
    let s4 := s3.mul 6 6
    let s5 := s4.gate .pos 3 .pos 2
    let s6 := s5.gate .pos 2 .pos 1
    let s7 := s6.gate .pos 1 .pos 0
    let s8 := s7.div 7 0
    let s9 := s8.div 9 1
    let s10 := s9.div 11 2
    let s11 := s10.div 13 3
    s11
  ports := ![(false, 3), (true, 2), (true, 1), (true, 0)]

theorem inv443_cost : inv443.cost = 11 := rfl

private def inv443Eval (x : Vec 4 F) : Vec 4 F :=
  let N := (x 0 * x 0 + x 1 * x 1) + (x 2 * x 2 + x 3 * x 3)
  ![x 0 / N, -(x 1 / N), -(x 2 / N), -(x 3 / N)]

private theorem inv443_eval (x : Vec 4 F) : inv443.run x = inv443Eval x := by
  funext k
  fin_cases k
  all_goals rfl

theorem inv443_run (x : Vec 4 F) : inv443.run x = inverse x := by
  rw [inv443_eval]
  have hN : (x 0 * x 0 + x 1 * x 1) + (x 2 * x 2 + x 3 * x 3) = normSq x 0 := by
    simp only [normSq, dot, pairing, Fin.sum_univ_four]
    ring
  funext k
  fin_cases k <;> simp [inv443Eval, inverse, conjQ, hN, neg_div]

theorem sqSum_vars_ne_zero : ∑ m, vars 4 ℝ m ^ 2 ≠ 0 := by
  intro h
  exact vars_ne_zero (F := ℝ) 0 (sum_sq_eq_zero (vars 4 ℝ) h 0)

theorem normSq_vars : normSq (vars 4 ℝ) 0 = ∑ m, vars 4 ℝ m ^ 2 := by
  simp [normSq, dot, pairing, sq]

theorem inv443_defined : inv443.steps.Defined (vars 4 ℝ) := by
  have hN : (vars 4 ℝ 0 * vars 4 ℝ 0 + vars 4 ℝ 1 * vars 4 ℝ 1) +
      (vars 4 ℝ 2 * vars 4 ℝ 2 + vars 4 ℝ 3 * vars 4 ℝ 3) ≠ 0 := by
    have := sqSum_vars_ne_zero
    rw [Fin.sum_univ_four] at this
    convert this using 1
    ring
  exact ⟨⟨⟨⟨trivial, hN⟩, hN⟩, hN⟩, hN⟩

theorem inverse_attains : DivisionAt (inverse (F := RatFun 4 ℝ)) 4 3 4 :=
  ⟨inv443, inv443_defined, inv443_run _⟩

/-! ### Gates -/

theorem sum_smul_sq_vars_eq_zero {n : ℕ} (r : Fin n → ℝ)
    (h : ∑ m, r m • vars n ℝ m ^ 2 = 0) (m : Fin n) : r m = 0 := by
  have hp : ∑ i, MvPolynomial.C (r i) * MvPolynomial.X i ^ 2 =
      (0 : MvPolynomial (Fin n) ℝ) := by
    apply IsFractionRing.injective (MvPolynomial (Fin n) ℝ) (RatFun n ℝ)
    simpa [map_sum, Algebra.smul_def, vars, MvPolynomial.algebraMap_eq,
      IsScalarTower.algebraMap_apply ℝ (MvPolynomial (Fin n) ℝ) (RatFun n ℝ)] using h
  have := congrArg (MvPolynomial.eval (Pi.single m 1)) hp
  simpa [Pi.single_apply] using this

/-- The first output is homogeneous only for weight vectors with equal entries. -/
theorem homSpace_inverse_le :
    homSpace {inverse (vars 4 ℝ) 0} ≤ Submodule.span ℝ {fun _ => (1 : ℝ)} := by
  intro l hl
  obtain ⟨c, hc⟩ := hl _ rfl
  have hN : ∑ m, vars 4 ℝ m ^ 2 ≠ 0 := sqSum_vars_ne_zero
  have hx0 : vars 4 ℝ 0 ≠ 0 := vars_ne_zero 0
  have ho : inverse (vars 4 ℝ) 0 = vars 4 ℝ 0 / ∑ m, vars 4 ℝ m ^ 2 := by
    simp [inverse, conjQ, normSq_vars]
  rw [ho] at hc
  have hmul := euler_mul l (vars 4 ℝ 0 / ∑ m, vars 4 ℝ m ^ 2) (∑ m, vars 4 ℝ m ^ 2)
  rw [div_mul_cancel₀ _ hN, hc, euler_vars] at hmul
  have hEN : euler l (∑ m, vars 4 ℝ m ^ 2) = ∑ m, (2 * l m) • vars 4 ℝ m ^ 2 := by
    simp only [Fin.sum_univ_four, euler_add, sq, euler_mul, euler_vars]
    simp only [Algebra.smul_def, map_mul, map_ofNat]
    ring
  rw [hEN] at hmul
  obtain ⟨N, hNe⟩ : ∃ N, N = ∑ m, vars 4 ℝ m ^ 2 := ⟨_, rfl⟩
  obtain ⟨S, hSe⟩ : ∃ S, S = ∑ m, (2 * l m) • vars 4 ℝ m ^ 2 := ⟨_, rfl⟩
  rw [← hNe, ← hSe] at hmul
  rw [← hNe] at hN
  have hdiv : (vars 4 ℝ 0 / N) * N = vars 4 ℝ 0 := div_mul_cancel₀ _ hN
  have e : vars 4 ℝ 0 * ((algebraMap ℝ (RatFun 4 ℝ) (l 0) - algebraMap ℝ (RatFun 4 ℝ) c) * N
      - S) = 0 := by
    rw [Algebra.smul_def, Algebra.smul_def] at hmul
    linear_combination N * hmul + (S + N * algebraMap ℝ (RatFun 4 ℝ) c) * hdiv
  have e' := (mul_eq_zero.mp e).resolve_left hx0
  have key : ∑ m, (2 * l m + c - l 0) • vars 4 ℝ m ^ 2 = 0 := by
    rw [hNe, hSe] at e'
    simp only [Fin.sum_univ_four, Algebra.smul_def, map_add, map_sub, map_mul,
      map_ofNat] at e' ⊢
    linear_combination -e'
  have hl' : ∀ m, l m = (l 0 - c) / 2 := fun m => by
    have := sum_smul_sq_vars_eq_zero _ key m
    linarith
  refine Submodule.mem_span_singleton.mpr ⟨(l 0 - c) / 2, funext fun m => ?_⟩
  simp [hl' m]

theorem inverse_gates {p g D : ℕ} (c : DivProgram 4 4 p g D)
    (hd : c.steps.Defined (vars 4 ℝ)) (hc : c.run (vars 4 ℝ) = inverse (vars 4 ℝ)) : 3 ≤ g := by
  have := c.gate_bound hd 0 (r := 1) (by
    rw [hc]
    exact (Submodule.finrank_mono homSpace_inverse_le).trans
      ((finrank_span_le_card ({fun _ => (1 : ℝ)} : Set (Fin 4 → ℝ))).trans (by simp)))
  omega

/-! ### Products and divisions -/

/-- The budget of the inverse argument: a tower of length at most three, over whose field every
value is affine, or a good direction `d` and a pole budget along `d` plus three. -/
def InvBudget (V : Set (RatFun 4 ℝ)) (k : ℕ) : Prop :=
  (∃ gs, IsTower gs ∧ gs.length ≤ 3 ∧ gs.length ≤ k ∧ ∀ v ∈ V, Aff (towerField gs) v) ∨
    ∃ d, ∃ hd : Good d, ∃ k', 3 + k' ≤ k ∧ PoleBudget (lineInt hd) (lineAff d) V k'

theorem vars_mem_lineAff (d : Fin 4 → RatFun 4 ℝ) (m : Fin 4) : vars 4 ℝ m ∈ lineAff d :=
  ⟨d m, sigma_vars d m⟩

/-- A tower of length at most three gives a good direction along which all values are
affine. -/
theorem IsTower.good_of_le_three {gs : List (RatFun 4 ℝ)} (ht : IsTower gs) (hl : gs.length ≤ 3)
    {V : Set (RatFun 4 ℝ)} (hV : ∀ v ∈ V, Aff (towerField gs) v) :
    ∃ d : Fin 4 → RatFun 4 ℝ, ∃ _ : Good d, V ⊆ (lineAff d : Set (RatFun 4 ℝ)) := by
  obtain ⟨d, hd0, hfix, hgood⟩ := ht.exists_good (by omega) (by norm_num)
  exact ⟨d, ⟨hd0, hgood⟩, fun v hv => (hV v hv).isAffine (fun e he => hfix he)⟩

theorem InvBudget.nonscalar {V : Set (RatFun 4 ℝ)} {k : ℕ} (h : InvBudget V k)
    {w : RatFun 4 ℝ} (hw : NonscalarStep V w) : InvBudget (insert w V) (k + 1) := by
  rcases h with ⟨gs, ht, hl3, hlk, hV⟩ | ⟨d, hd, k', hk, hb⟩
  · by_cases hlt : gs.length < 3
    · rcases ht.step hV hw with h | ⟨g', ht', h⟩
      · exact Or.inl ⟨gs, ht, hl3, by omega, h⟩
      · exact Or.inl ⟨g' :: gs, ht', by simp; omega, by simp; omega, h⟩
    · obtain ⟨d, hd, hVA⟩ := ht.good_of_le_three hl3 hV
      have hb := (PoleBudget.of_subset (lineAff_le_lineInt hd) hVA).nonscalar
        (lineAff_le_lineInt hd) (one_mem_lineAff d) (lineInt_mul hd) (lineInt_div hd) hw
      exact Or.inr ⟨d, hd, 1, by omega, hb⟩
  · exact Or.inr ⟨d, hd, k' + 1, by omega, hb.nonscalar (lineAff_le_lineInt hd)
      (one_mem_lineAff d) (lineInt_mul hd) (lineInt_div hd) hw⟩

theorem InvBudget.gate {V : Set (RatFun 4 ℝ)} {k : ℕ} (h : InvBudget V k) {w : RatFun 4 ℝ}
    (hw : GateStep V w) : InvBudget (insert w V) k := by
  rcases h with ⟨gs, ht, hl3, hlk, hV⟩ | ⟨d, hd, k', hk, hb⟩
  · exact Or.inl ⟨gs, ht, hl3, hlk, Set.forall_mem_insert.mpr ⟨Aff.gate hV hw, hV⟩⟩
  · exact Or.inr ⟨d, hd, k', hk, hb.gate hw⟩

/-- An affine function divided by `∑ xₘ²` has a pole along every good direction, unless it is
zero. -/
theorem lineVal_div_sq {d : Fin 4 → RatFun 4 ℝ} (hd : Good d) {ℓ : RatFun 4 ℝ}
    (hℓ : ℓ ∈ lineAff d) (hℓ0 : ℓ ≠ 0) : ℓ / ∑ m, vars 4 ℝ m ^ 2 ∉ lineInt hd := by
  intro hmem
  change lineVal hd _ ≤ 1 at hmem
  rw [map_div₀, lineVal_aff hd hℓ hℓ0, one_div] at hmem
  have hlt := lineVal_sq_lt_one hd
  have hpos : 0 < lineVal hd (∑ m, vars 4 ℝ m ^ 2) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr sqSum_vars_ne_zero)
  exact absurd hmem (not_le.mpr ((one_lt_inv₀ hpos).mpr hlt))

theorem inverse_vars_eq (k : Fin 4) :
    inverse (vars 4 ℝ) k = (![1, -1, -1, -1] k : ℝ) • vars 4 ℝ k / ∑ m, vars 4 ℝ m ^ 2 := by
  rw [inverse, normSq_vars]
  fin_cases k <;> simp [conjQ]

theorem inverse_independent {d : Fin 4 → RatFun 4 ℝ} (hd : Good d) :
    LinearIndependent ℝ (fun k => (lineInt hd).mkQ (inverse (vars 4 ℝ) k)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc'
  have hc : ∑ k, c k • inverse (vars 4 ℝ) k ∈ lineInt hd := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
    simpa using hc'
  have hsum : ∑ k, c k • inverse (vars 4 ℝ) k =
      (∑ k, (c k * ![1, -1, -1, -1] k) • vars 4 ℝ k) / ∑ m, vars 4 ℝ m ^ 2 := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inverse_vars_eq]
    simp only [Algebra.smul_def, map_mul]
    ring
  rw [hsum] at hc
  have hℓ : ∑ k, (c k * ![1, -1, -1, -1] k) • vars 4 ℝ k ∈ lineAff d :=
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (vars_mem_lineAff d k)
  by_cases h0 : ∑ k, (c k * ![1, -1, -1, -1] k) • vars 4 ℝ k = 0
  · intro k
    have := vars_linearIndependent _ h0 k
    fin_cases k <;> simpa using this
  · exact absurd hc (lineVal_div_sq hd hℓ h0)

theorem inverse_not_mem {d : Fin 4 → RatFun 4 ℝ} (hd : Good d) :
    inverse (vars 4 ℝ) 0 ∉ lineInt hd := by
  rw [inverse_vars_eq]
  refine lineVal_div_sq hd (Submodule.smul_mem _ _ (vars_mem_lineAff d 0)) ?_
  simpa using vars_ne_zero (F := ℝ) 0

theorem inverse_products {p g D : ℕ} (c : DivProgram 4 4 p g D)
    (hd : c.steps.Defined (vars 4 ℝ)) (hc : c.run (vars 4 ℝ) = inverse (vars 4 ℝ)) :
    8 ≤ p + D := by
  have hb : InvBudget (Set.range (c.steps.run (vars 4 ℝ))) (p + D) :=
    c.steps.reach (fun V a _ => InvBudget V a) (vars 4 ℝ)
      (Or.inl ⟨[], trivial, by simp, le_rfl, by rintro _ ⟨m, rfl⟩; exact Aff.vars m⟩)
      (fun _ _ _ _ h hw => h.gate hw) (fun _ _ _ _ h hw => h.nonscalar hw) hd
  have ho : ∀ k, inverse (vars 4 ℝ) k ∈ Set.range (c.steps.run (vars 4 ℝ)) ∨
      -inverse (vars 4 ℝ) k ∈ Set.range (c.steps.run (vars 4 ℝ)) := by
    intro k
    obtain ⟨w, hw, hk⟩ := c.run_mem (vars 4 ℝ) k
    rw [hc] at hk
    rcases hk with hk | hk
    · exact Or.inl (hk ▸ hw)
    · exact Or.inr (by rw [hk, neg_neg]; exact hw)
  rcases hb with ⟨gs, ht, hl3, -, hV⟩ | ⟨d, hd', k', hk, hb⟩
  · obtain ⟨d, hd', hVA⟩ := ht.good_of_le_three hl3 hV
    exfalso
    apply inverse_not_mem hd'
    rcases ho 0 with h | h
    · exact lineAff_le_lineInt hd' (hVA h)
    · simpa using (lineInt hd').neg_mem (lineAff_le_lineInt hd' (hVA h))
  · have := hb.final (lineAff_le_lineInt hd') _ ho (inverse_independent hd')
      ⟨0, inverse_not_mem hd'⟩
    omega

/-- The least total cost of the quaternion inverse with divisions is 11. -/
theorem inverse_11 : OptimalDivTotal (DivisionAt (inverse (F := RatFun 4 ℝ))) 11 where
  lower := by
    rintro p g D ⟨c, hd, hc⟩
    have := inverse_gates c hd hc
    have := inverse_products c hd hc
    omega
  attains := ⟨4, 3, 4, inverse_attains, rfl⟩

/-- Every program for the inverse has at least eight products and divisions and at least three
gates. -/
theorem inverse_bounds {p g D : ℕ} (h : DivisionAt (inverse (F := RatFun 4 ℝ)) p g D) :
    8 ≤ p + D ∧ 3 ≤ g := by
  obtain ⟨c, hd, hc⟩ := h
  exact ⟨inverse_products c hd hc, inverse_gates c hd hc⟩

end

end QuaternionComplexity
