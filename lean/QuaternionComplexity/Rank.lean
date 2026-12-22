import QuaternionComplexity.Decomposition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! All the rank arguments here are over fields. In particular they
do not relax an arbitrary real circuit by reducing its coefficients. -/
namespace QuaternionComplexity

variable {n p I J D : ℕ} {F : Type*} [Field F] {ι : Type*}

def innerLin (u : Vec n F) : Vec n F →ₗ[F] F where
  toFun := pairing u
  map_add' x y := by simp [pairing, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp [pairing, Finset.mul_sum, mul_left_comm]

@[simp] theorem innerLin_apply (u x : Vec n F) : innerLin u x = pairing u x := rfl

@[simp] theorem pairing_axis (x : Vec n F) (i : Fin n) : pairing x (axis i) = x i := by
  simp [pairing, axis, mul_ite]

@[simp] theorem axis_pairing (x : Vec n F) (i : Fin n) : pairing (axis i) x = x i := by
  simp [pairing, axis, ite_mul]

@[simp] theorem zero_pairing (x : Vec n F) : pairing 0 x = 0 := by simp [pairing]
@[simp] theorem pairing_zero (x : Vec n F) : pairing x 0 = 0 := by simp [pairing]

theorem rank_of_joint_kernel [Fintype ι] (u : ι → Vec n F →ₗ[F] F)
    (h : ∀ x, (∀ i, u i x = 0) → x = 0) : n ≤ Fintype.card ι := by
  let f : Vec n F →ₗ[F] (ι → F) := LinearMap.pi u
  have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp
    (LinearMap.ker_eq_bot'.mpr (fun x hx => h x (fun i => congrFun hx i)))
  simpa [Vec,Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj

theorem rank_of_pairings [Fintype ι] (u : ι → Vec n F)
    (h : ∀ x, (∀ i, pairing (u i) x = 0) → x = 0) : n ≤ Fintype.card ι :=
  rank_of_joint_kernel (fun i => innerLin (u i)) h

theorem exists_perp [Fintype ι] (u : ι → Vec n F) (h : Fintype.card ι < n) :
    ∃ x : Vec n F, x ≠ 0 ∧ ∀ i, pairing (u i) x = 0 := by
  by_contra! he
  exact h.not_ge (rank_of_pairings u (fun x hx => by
    by_contra hn
    obtain ⟨i, hi⟩ := he x hn
    exact hi (hx i)))

theorem Formula.left_lower {f : Vec I F → Vec J F → Vec D F}
    (v : Formula f p) (h : ∀ x, (∀ y, f x y = 0) → x = 0) : I ≤ p := by
  suffices I ≤ Fintype.card (Fin p) by simpa using this
  apply rank_of_pairings v.a
  intro x hx
  apply h
  intro y
  funext k
  rw [← v.eval]
  simp [hx]

end QuaternionComplexity
