import QuaternionComplexity.Rot.Proper
import QuaternionComplexity.Totals

/-! Sharp front in the model with all wire degrees bounded by two
and constant-factor products charged as scalings. -/
noncomputable section
namespace QuaternionComplexity
open MvPolynomial

variable {m p g : ℕ} {F : Type*} [Field F] [CharZero F]

namespace Rot

structure ProperOnly (s : Net 5 m p g) : Prop where
  degree : s.quadratic
  count : s.proper = p

theorem ProperOnly.start : ProperOnly (.start (n := 5)) := by
  refine ⟨fun i => ?_,rfl⟩
  fin_cases i <;> simp [Net.ambient]

theorem ProperOnly.gate {s : Net 5 m p g} {a b i j} (h : ProperOnly s) :
    ProperOnly (s.gate a i b j) := by
  refine ⟨fun k => ?_,h.count⟩
  cases k using Fin.cases with
  | succ k => simpa only [Net.ambient,Fin.cons_succ] using h.degree k
  | zero =>
    simp only [Net.ambient,Fin.cons_zero]
    apply (totalDegree_add _ _).trans
    apply max_le
    · exact (totalDegree_mul _ _).trans (by simpa using h.degree i)
    exact (totalDegree_mul _ _).trans (by simpa using h.degree j)

theorem ProperOnly.mul {s : Net 5 m p g} {i j} (h : ProperOnly s)
    (x : ∃ k, s.ambient i = X k) (y : ∃ k, s.ambient j = X k) : ProperOnly (s.mul i j) := by
  obtain ⟨k,hx⟩ := x
  obtain ⟨l,hy⟩ := y
  refine ⟨fun t => ?_,?_⟩
  · cases t using Fin.cases with
    | succ t => simpa only [Net.ambient,Fin.cons_succ] using h.degree t
    | zero =>
      simp only [Net.ambient,Fin.cons_zero,hx,hy]
      exact (totalDegree_mul _ _).trans (by simp)
  rw [Net.proper,hx,hy,h.count]
  simp

theorem unit9_proper : ProperOnly Witness.rotUnit9.steps := by
  unfold Witness.rotUnit9
  repeat' first | apply ProperOnly.gate | apply ProperOnly.mul | exact ProperOnly.start |
    exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩

theorem unit10_proper : ProperOnly Witness.rotUnit10.steps := by
  unfold Witness.rotUnit10
  repeat' first | apply ProperOnly.gate | apply ProperOnly.mul | exact ProperOnly.start |
    exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩

end Rot

theorem unitQuadratic_bounds (a : UnitQuadraticAt F p g) :
    (9 ≤ p ∧ 11 ≤ g) ∨ (10 ≤ p ∧ 10 ≤ g) := by
  obtain ⟨_,_,_,h,hg,hp,o⟩ := Rot.proper_extract a
  have := Rot.products h o
  have := Rot.gate_bounds h o
  omega

variable (F : Type*) [Field F] [CharZero F]

theorem unitQuadratic_front : IsFront (UnitQuadraticAt F) [(9,11),(10,10)] := by
  have a : UnitQuadraticAt F 9 11 := ⟨_,_,Witness.rotUnit9,Rot.unit9_proper.degree,
    Rot.unit9_proper.count,rfl,Witness.rotUnit9_correct⟩
  have b : UnitQuadraticAt F 10 10 := ⟨_,_,Witness.rotUnit10,Rot.unit10_proper.degree,
    Rot.unit10_proper.count,rfl,Witness.rotUnit10_correct⟩
  exact front_pair a b (by decide) (by decide) (fun _ _ => unitQuadratic_bounds)

theorem unitQuadratic_20 : OptimalTotal (UnitQuadraticAt F) 20 :=
  (unitQuadratic_front F).optimalTotal (by simp) (by simp)

end QuaternionComplexity
