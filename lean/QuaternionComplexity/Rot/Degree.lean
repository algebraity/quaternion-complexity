import QuaternionComplexity.Rot.Front
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-! A second convention for degree-two unit rotation (M₂ᵁ).
Every wire, including intermediate wires, has ambient degree at most
two. A multiplication by a computed constant counts as one linear
operation. These tests are made before restricting to the sphere. -/
noncomputable section
namespace QuaternionComplexity
open MvPolynomial Finset

variable {m p g : ℕ} {F : Type*} [Field F]

def Net.ambient : {m p g : ℕ} → Net 5 m p g → Fin m → Pol 4
  | _,_,_, .start => ![X 0,X 1,X 2,X 3,1]
  | _,_,_, .gate s a i b j =>
    Fin.cons (C (a.act 1) * s.ambient i + C (b.act 1) * s.ambient j) s.ambient
  | _,_,_, .mul s i j => Fin.cons (s.ambient i * s.ambient j) s.ambient

def Net.quadratic (s : Net 5 m p g) := ∀ i, (s.ambient i).totalDegree ≤ 2

def Net.proper : {m p g : ℕ} → Net 5 m p g → ℕ
  | _,_,_, .start => 0
  | _,_,_, .gate s _ _ _ _ => s.proper
  | _,_,_, .mul s i j =>
    if (s.ambient i).totalDegree = 0 ∨ (s.ambient j).totalDegree = 0 then s.proper else s.proper + 1

def UnitQuadraticAt (F : Type*) [Field F] (m k : ℕ) : Prop :=
  ∃ p g, ∃ c : Program 5 9 p g, c.steps.quadratic ∧ c.steps.proper = m ∧ p+g = m+k ∧
    ∀ x : Vec 4 F, pairing x x = 1 → c.run (withOne x) = rotation x

theorem Net.ambient_eval (s : Net 5 m p g) (x : Rot.V) (i : Fin m) :
    eval x (s.ambient i) = s.run (withOne x) i := by
  induction s with
  | start => fin_cases i <;> simp [ambient,run,withOne]
  | mul s j k ih => cases i using Fin.cases <;> simp [ambient,run,ih]
  | gate s a j b k ih =>
    have h (w : Weight) (x : ℚ) : w.act 1 * x = w.act x := by
      cases w <;> norm_num [Weight.act] <;> ring
    cases i using Fin.cases <;> simp [ambient,run,ih,h]

namespace Rot

variable {u v : Pol 4}

def affinePoly (u : Pol 4) := IsAffineForm (fun x => eval x u)

theorem affinePoly.const (c : ℚ) : affinePoly (C c) :=
  ⟨c,0,fun x => by simp⟩

theorem affinePoly.add (hu : affinePoly u) (hv : affinePoly v) : affinePoly (u+v) := by
  obtain ⟨a,x,hx⟩ := hu
  obtain ⟨b,y,hy⟩ := hv
  dsimp only at hx hy
  refine ⟨a+b,x+y,fun z => ?_⟩
  change eval z (u+v) = _
  rw [map_add,hx,hy,pairing_add_left]
  ring

theorem affinePoly.sum {ι : Type} (S : Finset ι) (f : ι → Pol 4)
    (h : ∀ i ∈ S, affinePoly (f i)) : affinePoly (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using affinePoly.const 0
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (h _ (mem_insert_self ..)).add (ih (fun i hi => h _ (mem_insert_of_mem hi)))

theorem affine_of_degree (h : u.totalDegree ≤ 1) : affinePoly u := by
  rw [u.as_sum]
  refine affinePoly.sum _ _ (fun d hd => ?_)
  have small := (le_totalDegree hd).trans h
  rcases Nat.eq_zero_or_pos (d.sum fun _ n => n) with z|p
  · have e : d = 0 := by
      ext i
      by_cases hi : i ∈ d.support
      · exact (Finset.sum_eq_zero_iff.mp z) i hi
      exact not_ne_iff.mp (fun hn => hi (Finsupp.mem_support_iff.mpr hn))
    rw [e]
    exact affinePoly.const _
  obtain ⟨i,rfl⟩ := (Finsupp.sum_eq_one_iff d).mp (le_antisymm small p)
  rw [← C_mul_X_eq_monomial]
  exact ⟨0,u.coeff (Finsupp.single i 1) • (axis i : V),fun x => by simp⟩

theorem product_affine (h : (u*v).totalDegree ≤ 2)
    (hu : u.totalDegree ≠ 0) (hv : v.totalDegree ≠ 0) : affinePoly u ∧ affinePoly v := by
  have nu : u ≠ 0 := by rintro rfl;exact hu totalDegree_zero
  have nv : v ≠ 0 := by rintro rfl;exact hv totalDegree_zero
  rw [totalDegree_mul_of_isDomain nu nv] at h
  exact ⟨affine_of_degree (by omega),affine_of_degree (by omega)⟩

end Rot
end QuaternionComplexity
