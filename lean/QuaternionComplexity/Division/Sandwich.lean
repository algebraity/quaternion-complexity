import QuaternionComplexity.Maps
import QuaternionComplexity.Division.Poles
import QuaternionComplexity.Division.Homogeneity
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! The sandwich product `(q, v) ↦ q v q̄` for a pure quaternion `v`, with divisions. The inputs
are the four coordinates of `q` and the three coordinates of `v`, and the outputs are the three
imaginary coordinates of `q v q̄`. Its least total cost lies between 9 and 36.

* The program uses `q v q̄ = (s² - |w|²) v + 2 (w·v) w + 2 s (w × v)` for `q = s + w`, with
  `(p, g, D) = (22, 14, 0)`.
* Every program has at least five gates: the first output is homogeneous only for weight
  vectors that are constant on the coordinates of `q` and constant on those of `v`.
* Every program has at least four products and divisions. With at most three, every value is
  affine over the field of a tower of length at most three. Then some nonzero direction `δ` in
  the coordinates of `q` makes every value affine along the line `q + t δ`. The coefficient of
  `t²` in the outputs is `δ v δ̄`, whose norm is `|δ|⁴ |v|²`, so it cannot vanish. -/
namespace QuaternionComplexity

noncomputable section

section Target

variable {F : Type*} [CommRing F]

/-- The quaternion part of seven coordinates. -/
def qPart (x : Vec 7 F) : Vec 4 F := ![x 0, x 1, x 2, x 3]

/-- The pure quaternion part of seven coordinates. -/
def vPart (x : Vec 7 F) : Vec 3 F := ![x 4, x 5, x 6]

/-- The sandwich product `q v q̄` of a quaternion `q` and a pure quaternion `v`, as its three
imaginary coordinates. -/
def sandwich (x : Vec 7 F) : Vec 3 F :=
  im (hamilton (hamilton (qPart x) (pureQ (vPart x))) (conjQ (qPart x)))

theorem sandwich_eq (x : Vec 7 F) : sandwich x =
    ![(x 0 * x 0 + x 1 * x 1 - x 2 * x 2 - x 3 * x 3) * x 4 +
        2 * (x 1 * x 2 - x 0 * x 3) * x 5 + 2 * (x 1 * x 3 + x 0 * x 2) * x 6,
      2 * (x 1 * x 2 + x 0 * x 3) * x 4 + (x 0 * x 0 - x 1 * x 1 + x 2 * x 2 - x 3 * x 3) * x 5 +
        2 * (x 2 * x 3 - x 0 * x 1) * x 6,
      2 * (x 1 * x 3 - x 0 * x 2) * x 4 + 2 * (x 2 * x 3 + x 0 * x 1) * x 5 +
        (x 0 * x 0 - x 1 * x 1 - x 2 * x 2 + x 3 * x 3) * x 6] := by
  funext k
  fin_cases k <;>
    simp [sandwich, im, hamilton, pureQ, conjQ, qPart, vPart] <;> ring

/-- The norm of `q v q̄` is `|q|⁴ |v|²`. -/
theorem sandwich_norm (x : Vec 7 F) : ∑ k, sandwich x k ^ 2 =
    (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 2 * (x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2) := by
  rw [sandwich_eq, Fin.sum_univ_three]
  simp
  ring

end Target

/-! ### The program -/

/-- The program `sand_pure_eaw`: `(s² - |w|²) v + 2 (w·v) w + 2 s (w × v)`. -/
def sand2214 : DivProgram 7 3 22 14 0 where
  steps :=
    let s0 := DivNet.start (n := 7)
    let s1 := s0.mul 1 4
    let s2 := s1.mul 3 6
    let s3 := s2.mul 5 8
    let s4 := s3.gate .pos 2 .pos 1
    let s5 := s4.gate .pos 0 .pos 1
    let s6 := s5.mul 7 11
    let s7 := s6.mul 9 11
    let s8 := s7.mul 10 11
    let s9 := s8.mul 9 14
    let s10 := s9.mul 10 14
    let s11 := s10.mul 12 14
    let s12 := s11.gate .pos 5 .neg 4
    let s13 := s12.gate .pos 4 .neg 3
    let s14 := s13.gate .pos 3 .neg 2
    let s15 := s14.mul 14 14
    let s16 := s15.mul 16 16
    let s17 := s16.mul 18 18
    let s18 := s17.mul 20 20
    let s19 := s18.gate .pos 3 .neg 2
    let s20 := s19.gate .pos 0 .neg 2
    let s21 := s20.gate .pos 0 .neg 2
    let s22 := s21.mul 16 22
    let s23 := s22.mul 17 24
    let s24 := s23.mul 18 26
    let s25 := s24.mul 24 12
    let s26 := s25.mul 25 12
    let s27 := s26.mul 26 12
    let s28 := s27.gate .pos 5 .pos 2
    let s29 := s28.gate .pos 5 .pos 2
    let s30 := s29.gate .pos 5 .pos 2
    let s31 := s30.mul 9 34
    let s32 := s31.mul 10 36
    let s33 := s32.mul 11 38
    let s34 := s33.gate .pos 2 .twice 5
    let s35 := s34.gate .pos 2 .twice 5
    let s36 := s35.gate .pos 2 .twice 5
    s36
  ports := ![(false, 2), (false, 1), (false, 0)]

theorem sand2214_cost : sand2214.cost = 36 := rfl

section Program

variable {F : Type*} [Field F]

private def sand2214Eval (x : Vec 7 F) : Vec 3 F :=
  let p11 := x 1 * x 4
  let p22 := x 2 * x 5
  let p33 := x 3 * x 6
  let d1 := p11 + p22
  let dd := d1 + p33
  let q23 := x 2 * x 6
  let q32 := x 3 * x 5
  let q31 := x 3 * x 4
  let q13 := x 1 * x 6
  let q12 := x 1 * x 5
  let q21 := x 2 * x 4
  let c1 := q23 + -(q32)
  let c2 := q31 + -(q13)
  let c3 := q12 + -(q21)
  let S0 := x 0 * x 0
  let S1 := x 1 * x 1
  let S2 := x 2 * x 2
  let S3 := x 3 * x 3
  let e1 := S0 + -(S1)
  let e2 := e1 + -(S2)
  let e := e2 + -(S3)
  let k1 := dd * x 1
  let k2 := dd * x 2
  let k3 := dd * x 3
  let l1 := x 0 * c1
  let l2 := x 0 * c2
  let l3 := x 0 * c3
  let j1 := k1 + l1
  let j2 := k2 + l2
  let j3 := k3 + l3
  let m1 := e * x 4
  let m2 := e * x 5
  let m3 := e * x 6
  let o1 := m1 + 2*j1
  let o2 := m2 + 2*j2
  let o3 := m3 + 2*j3
  ![o1, o2, o3]

set_option maxRecDepth 5000 in
private theorem sand2214_eval (x : Vec 7 F) : sand2214.run x = sand2214Eval x := by
  funext k
  fin_cases k
  all_goals rfl

theorem sand2214_run (x : Vec 7 F) : sand2214.run x = sandwich x := by
  rw [sand2214_eval, sandwich_eq]
  funext k
  fin_cases k <;> simp [sand2214Eval] <;> ring

end Program

/-- Every program without divisions is defined. -/
theorem DivNet.defined_of_noDiv {n m p g : ℕ} {K : Type*} [Field K] (x : Vec n K) :
    ∀ c : DivNet n m p g 0, c.Defined x
  | .start => trivial
  | .gate prev _ _ _ _ => DivNet.defined_of_noDiv x prev
  | .mul prev _ _ => DivNet.defined_of_noDiv x prev

theorem sandwich_attains : DivisionAt (sandwich (F := RatFun 7 ℝ)) 22 14 0 :=
  ⟨sand2214, DivNet.defined_of_noDiv _ _, sand2214_run _⟩

/-! ### Gates -/

theorem algebraMap_C_eq {n : ℕ} (a : ℝ) :
    algebraMap (MvPolynomial (Fin n) ℝ) (RatFun n ℝ) (MvPolynomial.C a) =
      algebraMap ℝ (RatFun n ℝ) a := by
  rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

theorem algebraMap_X_eq {n : ℕ} (i : Fin n) :
    algebraMap (MvPolynomial (Fin n) ℝ) (RatFun n ℝ) (MvPolynomial.X i) = vars n ℝ i := rfl

/-- The first output is homogeneous only for weights that are constant on the coordinates of
`q` and constant on the coordinates of `v`. -/
theorem homSpace_sandwich_le :
    homSpace {sandwich (vars 7 ℝ) 0} ≤
      Submodule.span ℝ (Set.range ![![1, 1, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 1, 1]]) := by
  intro l hl
  obtain ⟨c, hc⟩ := hl _ rfl
  open MvPolynomial in
  let P : MvPolynomial (Fin 7) ℝ :=
    C (2 * l 0 + l 4 - c) * X 0 ^ 2 * X 4 + C (2 * l 1 + l 4 - c) * X 1 ^ 2 * X 4 -
      C (2 * l 2 + l 4 - c) * X 2 ^ 2 * X 4 - C (2 * l 3 + l 4 - c) * X 3 ^ 2 * X 4 +
      2 * C (l 1 + l 2 + l 5 - c) * X 1 * X 2 * X 5 - 2 * C (l 0 + l 3 + l 5 - c) * X 0 * X 3 * X 5 +
      2 * C (l 1 + l 3 + l 6 - c) * X 1 * X 3 * X 6 + 2 * C (l 0 + l 2 + l 6 - c) * X 0 * X 2 * X 6
  have hP : algebraMap _ (RatFun 7 ℝ) P = 0 := by
    have hE : euler l (sandwich (vars 7 ℝ) 0) - c • sandwich (vars 7 ℝ) 0 = 0 := by
      rw [hc, sub_self]
    rw [← hE, sandwich_eq]
    simp only [Matrix.cons_val_zero, euler_add, euler_sub, euler_mul, euler_vars, P, map_add,
      map_sub, map_mul, map_pow, map_ofNat, algebraMap_C_eq, algebraMap_X_eq, Algebra.smul_def,
      euler_two]
    ring
  have hP0 : P = 0 := (map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp hP
  have ev : ∀ z : Fin 7 → ℝ, MvPolynomial.eval z P = 0 := fun z => by rw [hP0, map_zero]
  have h1 := ev ![1, 0, 0, 0, 1, 0, 0]
  have h2 := ev ![0, 1, 0, 0, 1, 0, 0]
  have h3 := ev ![0, 0, 1, 0, 1, 0, 0]
  have h4 := ev ![0, 0, 0, 1, 1, 0, 0]
  have h5 := ev ![0, 1, 1, 0, 0, 1, 0]
  have h6 := ev ![0, 1, 0, 1, 0, 0, 1]
  simp [P] at h1 h2 h3 h4 h5 h6
  refine (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨![l 0, l 4], funext fun i => ?_⟩
  fin_cases i <;> simp <;> linarith

theorem sandwich_gates {p g D : ℕ} (c : DivProgram 7 3 p g D)
    (hd : c.steps.Defined (vars 7 ℝ)) (hc : c.run (vars 7 ℝ) = sandwich (vars 7 ℝ)) :
    5 ≤ g := by
  have := c.gate_bound hd 0 (r := 2) (by
    rw [hc]
    exact (Submodule.finrank_mono homSpace_sandwich_le).trans
      ((finrank_range_le_card _).trans (by simp)))
  omega

/-! ### Products and divisions -/

/-- The second difference of the outputs along a direction `δ` in the coordinates of `q` is
twice `δ v δ̄`. -/
theorem sandwich_second_difference {F : Type*} [CommRing F] (x d : Vec 7 F) (h4 : d 4 = 0)
    (h5 : d 5 = 0) (h6 : d 6 = 0) (k : Fin 3) :
    sandwich (fun m => x m + 1 * d m) k + sandwich (fun m => x m + -1 * d m) k -
      2 * sandwich x k = 2 * sandwich ![d 0, d 1, d 2, d 3, x 4, x 5, x 6] k := by
  rw [sandwich_eq, sandwich_eq, sandwich_eq, sandwich_eq]
  fin_cases k <;> simp [h4, h5, h6] <;> ring

theorem map_sandwich {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : Vec 7 R)
    (k : Fin 3) : φ (sandwich x k) = sandwich (fun m => φ (x m)) k := by
  rw [sandwich_eq, sandwich_eq]
  fin_cases k <;> simp [map_ofNat]

theorem sandwich_products {p g D : ℕ} (c : DivProgram 7 3 p g D)
    (hd : c.steps.Defined (vars 7 ℝ)) (hc : c.run (vars 7 ℝ) = sandwich (vars 7 ℝ)) :
    4 ≤ p + D := by
  by_contra hlt
  obtain ⟨gs, ht, hl, hV⟩ := c.steps.exists_tower hd
  obtain ⟨L, hL, hfix⟩ := ht.constraints
  obtain ⟨d, hd0, hS, hLd⟩ := exists_direction L ({0, 1, 2, 3} : Finset (Fin 7))
    (by rw [hL]; simp; omega)
  have hle := (hfix d hLd).1
  have h4 : d 4 = 0 := hS 4 (by decide)
  have h5 : d 5 = 0 := hS 5 (by decide)
  have h6 : d 6 = 0 := hS 6 (by decide)
  -- every output is affine along `d`
  have haff : ∀ k, IsAffine d (algebraMap _ (RatFun 7 ℝ)
      (sandwich (fun i : Fin 7 => (MvPolynomial.X i : MvPolynomial (Fin 7) ℝ)) k)) := by
    intro k
    rw [map_sandwich]
    obtain ⟨w, hw, hk⟩ := c.run_mem (vars 7 ℝ) k
    rw [hc] at hk
    have hwa : IsAffine d w := (hV w hw).isAffine (fun e he => hle he)
    change IsAffine d (sandwich (vars 7 ℝ) k)
    rcases hk with hk | hk
    · rw [hk]; exact hwa
    · rw [hk]; exact hwa.neg
  -- so the second difference vanishes
  have hQ : ∀ k, sandwich ![d 0, d 1, d 2, d 3, vars 7 ℝ 4, vars 7 ℝ 5, vars 7 ℝ 6] k = 0 := by
    intro k
    obtain ⟨e, he⟩ := isAffine_eval (haff k)
    have e1 := he 1
    have e2 := he (-1)
    rw [map_sandwich, map_sandwich] at e1 e2
    simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X] at e1 e2
    have := sandwich_second_difference (vars 7 ℝ) d h4 h5 h6 k
    change sandwich (fun m => vars 7 ℝ m + 1 * d m) k = sandwich (vars 7 ℝ) k + e * 1 at e1
    change sandwich (fun m => vars 7 ℝ m + -1 * d m) k = sandwich (vars 7 ℝ) k + e * -1 at e2
    rw [e1, e2] at this
    have h2 : (2 : RatFun 7 ℝ) ≠ 0 := two_ne_zero
    refine (mul_eq_zero.mp ?_).resolve_left h2
    rw [← this]
    ring
  -- the norm of `δ v δ̄` is `|δ|⁴ |v|²`
  have hn := sandwich_norm ![d 0, d 1, d 2, d 3, vars 7 ℝ 4, vars 7 ℝ 5, vars 7 ℝ 6]
  simp only [hQ, Fin.sum_univ_three] at hn
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Matrix.cons_val] at hn
  rcases mul_eq_zero.mp hn.symm with h | h
  · have hsq := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
    have hd' : ∀ i : Fin 4, ![d 0, d 1, d 2, d 3] i = 0 :=
      sum_sq_eq_zero (n := 7) ![d 0, d 1, d 2, d 3] (by simpa [Fin.sum_univ_four] using hsq)
    apply hd0
    funext m
    fin_cases m
    · simpa using hd' 0
    · simpa using hd' 1
    · simpa using hd' 2
    · simpa using hd' 3
    · exact h4
    · exact h5
    · exact h6
  · have := sum_sq_eq_zero (n := 7) ![vars 7 ℝ 4, vars 7 ℝ 5, vars 7 ℝ 6]
      (by simpa [Fin.sum_univ_three] using h) 0
    exact vars_ne_zero (F := ℝ) 4 (by simpa using this)

/-- Bounds for the sandwich product: every program has at least four products and divisions and
at least five gates, and the program `sand_pure_eaw` uses 22 products, 14 gates and no
divisions. -/
theorem sandwich_bounds :
    (∀ p g D, DivisionAt (sandwich (F := RatFun 7 ℝ)) p g D → 4 ≤ p + D ∧ 5 ≤ g) ∧
      DivisionAt (sandwich (F := RatFun 7 ℝ)) 22 14 0 := by
  refine ⟨fun p g D ⟨c, hd, hc⟩ => ⟨sandwich_products c hd hc, sandwich_gates c hd hc⟩,
    sandwich_attains⟩

/-- The least total cost of the sandwich product with divisions lies between 9 and 36. -/
theorem sandwich_total :
    (∀ p g D, DivisionAt (sandwich (F := RatFun 7 ℝ)) p g D → 9 ≤ p + g + D) ∧
      ∃ p g D, DivisionAt (sandwich (F := RatFun 7 ℝ)) p g D ∧ p + g + D = 36 := by
  refine ⟨fun p g D h => ?_, 22, 14, 0, sandwich_attains, rfl⟩
  have := sandwich_bounds.1 p g D h
  omega

end

end QuaternionComplexity
