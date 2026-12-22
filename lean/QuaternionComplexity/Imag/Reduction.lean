import QuaternionComplexity.Imag.Budget
import Mathlib.Algebra.Field.ZMod

/-! Reduction of dyadic expressions to the field with three elements.
The relation is deliberately partial on ℚ. Its arithmetic rules only
need representatives whose denominators are 1 modulo three. -/
namespace QuaternionComplexity.Imag
open Finset
abbrev K := ZMod 3

def Mod3 (x : ℚ) (u : K) :=
  ∃ a b : ℤ, (b : K) = 1 ∧ (b : ℚ) * x = (a : ℚ) ∧ (a : K) = u

namespace Mod3
variable {x y : ℚ} {u v : K}

theorem unique (h : Mod3 x u) (k : Mod3 x v) : u = v := by
  obtain ⟨a,b,hb,he,rfl⟩ := h
  obtain ⟨c,d,hd,hf,rfl⟩ := k
  have eq : d*a = b*c := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul,Int.cast_mul,← he,← hf]
    ring
  have hh := congrArg (Int.cast (R := K)) eq
  simpa [hb,hd] using hh

theorem zero : Mod3 0 0 := ⟨0,1,by simp⟩
theorem one : Mod3 1 1 := ⟨1,1,by simp⟩
theorem half : Mod3 (1/2) (-1) := ⟨-1,-2,by decide,by norm_num,by simp⟩

theorem ne (h : Mod3 x u) (hu : u ≠ 0) : x ≠ 0 := fun e => hu (h.unique (e.symm ▸ zero))

theorem neg (h : Mod3 x u) : Mod3 (-x) (-u) := by
  obtain ⟨a,b,hb,he,rfl⟩ := h
  exact ⟨-a,b,hb,by rw [mul_neg,he,Int.cast_neg],by simp⟩

theorem add (h : Mod3 x u) (k : Mod3 y v) : Mod3 (x+y) (u+v) := by
  obtain ⟨a,b,hb,he,rfl⟩ := h
  obtain ⟨c,d,hd,hf,rfl⟩ := k
  refine ⟨d*a+b*c,b*d,by simp [hb,hd],?_,by simp [hb,hd]⟩
  push_cast
  rw [← he,← hf]
  ring

theorem sub (h : Mod3 x u) (k : Mod3 y v) : Mod3 (x-y) (u-v) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]; exact h.add k.neg

theorem mul (h : Mod3 x u) (k : Mod3 y v) : Mod3 (x*y) (u*v) := by
  obtain ⟨a,b,hb,he,rfl⟩ := h
  obtain ⟨c,d,hd,hf,rfl⟩ := k
  refine ⟨a*c,b*d,by simp [hb,hd],?_,by simp⟩
  push_cast
  rw [← he,← hf]
  ring

theorem sum {I : Type*} (S : Finset I) {a : I → ℚ} {u : I → K} (h : ∀ i, Mod3 (a i) (u i)) :
    Mod3 (∑ i ∈ S, a i) (∑ i ∈ S, u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i).add ih

theorem scale (hs : Scale x) : ∃ u : K, u ≠ 0 ∧ Mod3 x u := by
  induction hs with
  | weight w =>
    have two : Mod3 (2*1) (1+1) := by rw [two_mul]; exact one.add one
    cases w
    · exact ⟨_,one_ne_zero,one⟩
    · exact ⟨_,by decide,one.neg⟩
    · exact ⟨_,by decide,two⟩
    · exact ⟨_,by decide,two.neg⟩
    · exact ⟨_,by decide,half⟩
    exact ⟨_,by decide,half.neg⟩
  | mul _ _ a b =>
    obtain ⟨u,hu,ha⟩ := a
    obtain ⟨v,hv,hb⟩ := b
    exact ⟨u*v,mul_ne_zero hu hv,ha.mul hb⟩

end Mod3

variable {m : ℕ}

def Reduce (x : Vec m ℚ) (u : Vec m K) := ∀ i, Mod3 (x i) (u i)

theorem Reduce.unique {x : Vec m ℚ} {u v : Vec m K} (hu : Reduce x u) (hv : Reduce x v) :
    u = v := funext fun i => (hu i).unique (hv i)

theorem Reduce.axis (i : Fin m) : Reduce (basis i) (QuaternionComplexity.axis i) := by
  intro j
  by_cases h : i = j
  · simpa [basis,QuaternionComplexity.axis,h] using Mod3.one
  simpa [basis,QuaternionComplexity.axis,h] using Mod3.zero

theorem Reduce.add {x y : Vec m ℚ} {u v : Vec m K} (hx : Reduce x u) (hy : Reduce y v) :
    Reduce (x+y) (u+v) := fun i => (hx i).add (hy i)

theorem Reduce.scale {x : Vec m ℚ} {u : Vec m K} {a : ℚ} {b : K} (h : Mod3 a b)
    (hx : Reduce x u) : Reduce (a • x) (b • u) := fun i => h.mul (hx i)

end QuaternionComplexity.Imag
