import QuaternionComplexity.Maps
import Mathlib.Algebra.Quaternion

/-! Relate the concrete cost model to mathlib's quaternions. The
coordinate order and multiplication convention are fixed by
Quaternion.equivTuple, including the signs of the cross terms. -/
namespace QuaternionComplexity
open Quaternion

variable {R : Type*} [CommRing R]

theorem hamilton_eq_mul (a b : ℍ[R]) :
    hamilton (equivTuple R a) (equivTuple R b) = equivTuple R (a*b) := by
  simp only [equivTuple_apply,hamilton,Quaternion.re_mul,Quaternion.imI_mul,
    Quaternion.imJ_mul,Quaternion.imK_mul]
  rfl

theorem conjQ_eq_star (a : ℍ[R]) :
    conjQ (equivTuple R a) = equivTuple R (star a) := by
  simp [conjQ]

theorem square_eq_pow (a : ℍ[R]) :
    square (equivTuple R a) = equivTuple R (a^2) := by
  rw [square,hamilton_eq_mul,pow_two]

theorem normSq_eq_normSq (a : ℍ[R]) :
    normSq (equivTuple R a) 0 = Quaternion.normSq a := by
  simp [normSq,dot,pairing,Fin.sum_univ_succ,Quaternion.normSq_def',pow_two,add_assoc]

theorem pairing_eq_re (a b : ℍ[R]) :
    pairing (equivTuple R a) (equivTuple R b) = (star a * b).re := by
  simp [pairing,Fin.sum_univ_succ,add_assoc]

theorem commutator_eq_sub (a b : ℍ[R]) :
    pureQ (commutator (equivTuple R a) (equivTuple R b)) = equivTuple R (a*b-b*a) := by
  have h : equivTuple R (a*b-b*a) = equivTuple R (a*b) - equivTuple R (b*a) := by
    funext j
    fin_cases j <;> simp
  rw [commutator,h,← hamilton_eq_mul,← hamilton_eq_mul,commutator_eq]
  rfl

theorem imagProduct_eq (x y : Vec 3 R) :
    imagProduct x y = equivTuple R ((equivTuple R).symm (pureQ x) *
      (equivTuple R).symm (pureQ y)) := by
  rw [← hamilton_eq_mul,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

theorem imagProduct_split (x y : Vec 3 R) :
    (imagProduct x y 0, im (imagProduct x y)) = (-pairing x y, cross x y) := by
  apply Prod.ext
  · simp [imagProduct,pureQ,hamilton,pairing,Fin.sum_univ_succ]
    ring
  funext i
  fin_cases i <;> simp [imagProduct,im,pureQ,hamilton,cross]; ring

/-- Apply a row-major 3 by 3 matrix to the imaginary coordinates. -/
def applyRotation (a : Vec 9 R) (v : Vec 3 R) : Vec 3 R :=
  ![a 0*v 0 + a 1*v 1 + a 2*v 2, a 3*v 0 + a 4*v 1 + a 5*v 2, a 6*v 0 + a 7*v 1 + a 8*v 2]

theorem rotation_eq_sandwich (x : Vec 4 R) (v : Vec 3 R) :
    pureQ (applyRotation (rotation x) v) = hamilton (hamilton x (pureQ v)) (conjQ x) := by
  funext i
  fin_cases i <;> simp [applyRotation,rotation,pureQ,hamilton,conjQ] <;> ring

theorem rotation_eq_mul_star (a : ℍ[R]) (v : Vec 3 R) :
    pureQ (applyRotation (rotation (equivTuple R a)) v) =
      equivTuple R (a * (equivTuple R).symm (pureQ v) * star a) := by
  rw [rotation_eq_sandwich,conjQ_eq_star,← hamilton_eq_mul,← hamilton_eq_mul,
    Equiv.apply_symm_apply]

/-- The cost relation used throughout the multiplication proof can
equivalently be stated by running the circuit on mathlib quaternions. -/
theorem hamilton_iff_mul {F : Type*} [Field F] (p g : ℕ) :
    BilinearAt (hamilton (F := F)) p g ↔
      ∃ l r o, ∃ c : Circuit 4 4 4 l r p o, c.gates = g ∧ ∀ a b : ℍ[F],
        c.run (equivTuple F a) (equivTuple F b) = equivTuple F (a*b) := by
  constructor
  · rintro ⟨l,r,o,c,e,h⟩
    exact ⟨l,r,o,c,e,fun a b => (h _ _).trans (hamilton_eq_mul a b)⟩
  rintro ⟨l,r,o,c,e,h⟩
  refine ⟨l,r,o,c,e,fun x y => ?_⟩
  obtain ⟨a,rfl⟩ := (equivTuple F).surjective x
  obtain ⟨b,rfl⟩ := (equivTuple F).surjective y
  exact (h a b).trans (hamilton_eq_mul a b).symm

end QuaternionComplexity
