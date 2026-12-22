import QuaternionComplexity.Division.Model
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.LinearCombination

/-! Weighted homogeneity and the number of linear gates. For a weight vector `λ`, a rational
function `w` is `λ`-homogeneous of degree `c` when `∑ₘ λₘ xₘ ∂ₘ w = c w`, that is, when `w` is
an eigenvector of the Euler operator of `λ`. Products and quotients of homogeneous functions are
homogeneous. A sum of two homogeneous functions is homogeneous when their degrees agree, which
is one linear condition on `λ`. So the weights for which every value of a program is
homogeneous form a subspace of codimension at most the number of linear gates, and the
homogeneity of the outputs bounds the number of gates from below.

The logarithmic derivatives `xₘ ∂ₘ w` are computed by a ring homomorphism into the ring of
first-order jets `K ⊕ Kⁿ`, which sends `xₘ` to `xₘ (1 + εₘ)`. This is the formal version of
the Newton-dimension argument. It does not depend on how a rational function is written as a
quotient of polynomials. -/
namespace QuaternionComplexity

noncomputable section

open TrivSqZeroExt

variable {n : ℕ}

/-- First-order jets in `n` directions over the rational functions. -/
abbrev Jet (n : ℕ) := TrivSqZeroExt (RatFun n ℝ) (Fin n → RatFun n ℝ)

/-- The jet map on polynomials: `xₘ ↦ xₘ (1 + εₘ)`. -/
def jetPoly : MvPolynomial (Fin n) ℝ →+* Jet n :=
  MvPolynomial.eval₂Hom ((inlHom (RatFun n ℝ) (Fin n → RatFun n ℝ)).comp
    (algebraMap ℝ (RatFun n ℝ))) (fun m => inl (vars n ℝ m) + inr (Pi.single m (vars n ℝ m)))

theorem fst_jetPoly (p : MvPolynomial (Fin n) ℝ) :
    (jetPoly p).fst = algebraMap _ (RatFun n ℝ) p := by
  have : (fstHom ℝ (RatFun n ℝ) (Fin n → RatFun n ℝ)).toRingHom.comp jetPoly =
      algebraMap (MvPolynomial (Fin n) ℝ) (RatFun n ℝ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [jetPoly, MvPolynomial.algebraMap_eq,
        IsScalarTower.algebraMap_apply ℝ (MvPolynomial (Fin n) ℝ) (RatFun n ℝ)]
    · intro m
      simp [jetPoly, vars]
  exact congrArg (fun φ : MvPolynomial (Fin n) ℝ →+* RatFun n ℝ => φ p) this

theorem isUnit_jetPoly (y : nonZeroDivisors (MvPolynomial (Fin n) ℝ)) :
    IsUnit (jetPoly (y : MvPolynomial (Fin n) ℝ)) := by
  rw [isUnit_iff_isUnit_fst, fst_jetPoly, isUnit_iff_ne_zero]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero y.2)

/-- The jet map on rational functions. -/
def jet : RatFun n ℝ →+* Jet n :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin n) ℝ)) isUnit_jetPoly

theorem jet_algebraMap (p : MvPolynomial (Fin n) ℝ) :
    jet (algebraMap _ (RatFun n ℝ) p) = jetPoly p :=
  IsLocalization.lift_eq _ _

theorem fst_jet (w : RatFun n ℝ) : (jet w).fst = w := by
  have : (fstHom ℝ (RatFun n ℝ) (Fin n → RatFun n ℝ)).toRingHom.comp jet = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin n) ℝ))
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun m => ?_) <;>
      simp only [RingHom.comp_apply, jet_algebraMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        fstHom_apply, fst_jetPoly, RingHom.id_apply]
  exact congrArg (fun φ : RatFun n ℝ →+* RatFun n ℝ => φ w) this

/-- The logarithmic derivatives `xₘ ∂ₘ w`. -/
def logDeriv (w : RatFun n ℝ) : Fin n → RatFun n ℝ := (jet w).snd

/-- The Euler operator of the weight vector `λ`. -/
def euler (l : Fin n → ℝ) (w : RatFun n ℝ) : RatFun n ℝ := ∑ m, l m • logDeriv w m

theorem euler_add_weight (l l' : Fin n → ℝ) (w : RatFun n ℝ) :
    euler (l + l') w = euler l w + euler l' w := by
  simp only [euler, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem euler_smul_weight (a : ℝ) (l : Fin n → ℝ) (w : RatFun n ℝ) :
    euler (a • l) w = a • euler l w := by
  simp only [euler, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]

theorem euler_mul (l : Fin n → ℝ) (y z : RatFun n ℝ) :
    euler l (y * z) = y * euler l z + z * euler l y := by
  simp only [euler, logDeriv, map_mul, snd_mul, fst_jet, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun m _ => by rw [mul_smul_comm]
  · exact Finset.sum_congr rfl fun m _ => by rw [mul_smul_comm, mul_comm]

theorem euler_add (l : Fin n → ℝ) (y z : RatFun n ℝ) :
    euler l (y + z) = euler l y + euler l z := by
  simp only [euler, logDeriv, map_add, snd_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem euler_algebraMap (l : Fin n → ℝ) (r : ℝ) :
    euler l (algebraMap ℝ (RatFun n ℝ) r) = 0 := by
  rw [IsScalarTower.algebraMap_apply ℝ (MvPolynomial (Fin n) ℝ) (RatFun n ℝ)]
  simp [euler, logDeriv, jet_algebraMap, jetPoly, MvPolynomial.algebraMap_eq]

theorem euler_smul (l : Fin n → ℝ) (α : ℝ) (y : RatFun n ℝ) :
    euler l (α • y) = α • euler l y := by
  rw [Algebra.smul_def, euler_mul, euler_algebraMap, mul_zero, add_zero, Algebra.smul_def]

theorem euler_one (l : Fin n → ℝ) : euler l 1 = 0 := by
  simpa using euler_algebraMap l 1

theorem euler_neg (l : Fin n → ℝ) (y : RatFun n ℝ) : euler l (-y) = -euler l y := by
  have := euler_smul l (-1) y
  simpa using this

theorem euler_two (l : Fin n → ℝ) : euler l 2 = 0 := by
  have := euler_algebraMap l 2
  rwa [map_ofNat] at this

theorem euler_sub (l : Fin n → ℝ) (y z : RatFun n ℝ) : euler l (y - z) = euler l y - euler l z := by
  rw [sub_eq_add_neg, euler_add, euler_neg, ← sub_eq_add_neg]

theorem euler_vars (l : Fin n → ℝ) (m : Fin n) : euler l (vars n ℝ m) = l m • vars n ℝ m := by
  simp only [euler, logDeriv, vars, jet_algebraMap, jetPoly, MvPolynomial.eval₂Hom_X',
    snd_add, snd_inl, snd_inr, zero_add]
  rw [Finset.sum_eq_single m (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- The weight vectors for which every element of `V` is homogeneous. -/
def homSpace (V : Set (RatFun n ℝ)) : Submodule ℝ (Fin n → ℝ) where
  carrier := {l | ∀ w ∈ V, ∃ c : ℝ, euler l w = c • w}
  zero_mem' := fun w _ => ⟨0, by simp [euler]⟩
  add_mem' := by
    intro l l' hl hl' w hw
    obtain ⟨c, hc⟩ := hl w hw
    obtain ⟨c', hc'⟩ := hl' w hw
    refine ⟨c + c', ?_⟩
    simp only [euler, Pi.add_apply, add_smul, Finset.sum_add_distrib] at hc hc' ⊢
    rw [hc, hc']
  smul_mem' := by
    intro a l hl w hw
    obtain ⟨c, hc⟩ := hl w hw
    refine ⟨a * c, ?_⟩
    simp only [euler, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum] at hc ⊢
    rw [hc]

theorem mem_homSpace {V : Set (RatFun n ℝ)} {l : Fin n → ℝ} :
    l ∈ homSpace V ↔ ∀ w ∈ V, ∃ c : ℝ, euler l w = c • w := Iff.rfl

theorem homSpace_anti {V V' : Set (RatFun n ℝ)} (h : V ⊆ V') : homSpace V' ≤ homSpace V :=
  fun _ hl w hw => hl w (h hw)

theorem homSpace_neg (w : RatFun n ℝ) : homSpace {-w} = homSpace {w} := by
  ext l
  simp only [mem_homSpace, Set.mem_singleton_iff, forall_eq, euler_neg, smul_neg, neg_inj]

theorem homSpace_vars : homSpace (Set.range (vars n ℝ)) = ⊤ := by
  refine eq_top_iff.mpr fun l _ => ?_
  rintro _ ⟨m, rfl⟩
  exact ⟨l m, euler_vars l m⟩

/-- Products and quotients keep homogeneity. -/
theorem homSpace_nonscalar {V : Set (RatFun n ℝ)} {w : RatFun n ℝ} (hw : NonscalarStep V w) :
    homSpace V ≤ homSpace (insert w V) := by
  intro l hl
  refine Set.forall_mem_insert.mpr ⟨?_, hl⟩
  obtain ⟨y, hy, z, hz, h⟩ := hw
  obtain ⟨cy, hcy⟩ : ∃ c : ℝ, euler l y = c • y := by
    rcases hy with rfl | hy
    · exact ⟨0, by simp [euler_one]⟩
    · exact hl y hy
  obtain ⟨cz, hcz⟩ := hl z hz
  rcases h with rfl | ⟨hz0, rfl⟩
  · refine ⟨cy + cz, ?_⟩
    rw [euler_mul, hcy, hcz]
    simp only [Algebra.smul_def, map_add]
    ring
  · refine ⟨cy - cz, ?_⟩
    obtain ⟨q, hq⟩ : ∃ q, q = y / z := ⟨_, rfl⟩
    rw [← hq]
    have hyq : y = q * z := by rw [hq]; field_simp
    have h2 := euler_mul l q z
    rw [← hyq, hcy, hcz] at h2
    rw [hyq] at h2
    apply mul_left_cancel₀ hz0
    simp only [Algebra.smul_def, map_sub] at h2 ⊢
    linear_combination -h2

/-- A linear gate lowers the dimension of the homogeneity space by at most one. -/
theorem homSpace_gate {V : Set (RatFun n ℝ)} {w : RatFun n ℝ} (hw : GateStep V w) :
    Module.finrank ℝ (homSpace V) ≤ Module.finrank ℝ (homSpace (insert w V)) + 1 := by
  obtain ⟨y, hy, z, hz, α, β, rfl⟩ := hw
  let f : homSpace V →ₗ[ℝ] RatFun n ℝ :=
    { toFun := fun l => euler l.1 y * z - euler l.1 z * y
      map_add' := fun l l' => by
        simp only [Submodule.coe_add, euler_add_weight]
        ring
      map_smul' := fun a l => by
        rw [Submodule.coe_smul, euler_smul_weight, euler_smul_weight]
        simp only [RingHom.id_apply, Algebra.smul_def]
        ring }
  have hrange : LinearMap.range f ≤ Submodule.span ℝ {y * z} := by
    rintro _ ⟨l, rfl⟩
    obtain ⟨cy, hcy⟩ := l.2 y hy
    obtain ⟨cz, hcz⟩ := l.2 z hz
    refine Submodule.mem_span_singleton.mpr ⟨cy - cz, ?_⟩
    show _ = euler l.1 y * z - euler l.1 z * y
    rw [hcy, hcz]
    simp only [Algebra.smul_def, map_sub]
    ring
  have hker : (LinearMap.ker f).map (homSpace V).subtype ≤
      homSpace (insert (α • y + β • z) V) := by
    rintro _ ⟨l, hl, rfl⟩
    refine Set.forall_mem_insert.mpr ⟨?_, l.2⟩
    obtain ⟨cy, hcy⟩ := l.2 y hy
    obtain ⟨cz, hcz⟩ := l.2 z hz
    have hf : euler l.1 y * z - euler l.1 z * y = 0 := hl
    rw [hcy, hcz] at hf
    have hf' : (cy - cz) • (y * z) = 0 := by
      rw [← hf]; simp only [Algebra.smul_def, map_sub]; ring
    simp only [Submodule.subtype_apply, euler_add, euler_smul, hcy, hcz]
    rcases smul_eq_zero.mp hf' with hc | hc
    · refine ⟨cy, ?_⟩
      rw [show cz = cy by linarith]
      simp only [smul_add, smul_comm α, smul_comm β]
    · rcases mul_eq_zero.mp hc with rfl | rfl
      · exact ⟨cz, by simp [smul_comm β]⟩
      · exact ⟨cy, by simp [smul_comm α]⟩
  have h1 := f.finrank_range_add_finrank_ker
  have h2 : Module.finrank ℝ (LinearMap.range f) ≤ 1 :=
    (Submodule.finrank_mono hrange).trans ((finrank_span_le_card ({y * z} : Set _)).trans
      (by simp))
  have h3 : Module.finrank ℝ (LinearMap.ker f) ≤
      Module.finrank ℝ (homSpace (insert (α • y + β • z) V)) := by
    rw [← Submodule.finrank_map_subtype_eq (homSpace V) (LinearMap.ker f)]
    exact Submodule.finrank_mono hker
  omega

/-- For every program, `n` is at most the number of linear gates plus the dimension of the
space of weights for which every value is homogeneous. -/
theorem DivNet.gate_bound {m p g D : ℕ} (c : DivNet n m p g D) (hd : c.Defined (vars n ℝ)) :
    n ≤ Module.finrank ℝ (homSpace (Set.range (c.run (vars n ℝ)))) + g := by
  refine c.reach (fun V _ b => n ≤ Module.finrank ℝ (homSpace V) + b) (vars n ℝ) ?_ ?_ ?_ hd
  · rw [homSpace_vars, finrank_top, Module.finrank_fin_fun]
    omega
  · intro V a b w h hw
    have := homSpace_gate hw
    omega
  · intro V a b w h hw
    exact h.trans (by have := Submodule.finrank_mono (homSpace_nonscalar hw); omega)

/-- Gate count for a program whose output `o` has a homogeneity space of dimension at most
`r`. -/
theorem DivProgram.gate_bound {d p g D : ℕ} (c : DivProgram n d p g D)
    (hd : c.steps.Defined (vars n ℝ)) (k : Fin d) {r : ℕ}
    (hr : Module.finrank ℝ (homSpace {c.run (vars n ℝ) k}) ≤ r) : n ≤ r + g := by
  have hb := c.steps.gate_bound hd
  obtain ⟨w, hw, hk⟩ := c.run_mem (vars n ℝ) k
  have hsub : homSpace (Set.range (c.steps.run (vars n ℝ))) ≤ homSpace {c.run (vars n ℝ) k} := by
    rcases hk with hk | hk
    · rw [hk]; exact homSpace_anti (Set.singleton_subset_iff.mpr hw)
    · rw [hk, homSpace_neg]; exact homSpace_anti (Set.singleton_subset_iff.mpr hw)
  have := Submodule.finrank_mono hsub
  omega

end

end QuaternionComplexity
