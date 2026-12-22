import QuaternionComplexity.Rot.Quadratic
import QuaternionComplexity.Pad

/-! Redundant input products and gates can be added without
violating the degree bound or changing the classification of
any existing instruction. -/
noncomputable section
namespace QuaternionComplexity
open MvPolynomial

variable {m p g a b : ℕ} {F : Type*} [Field F] [CharZero F]

theorem Net.ambient_first (s : Net 5 m p g) : s.ambient (s.inputWire 0) = X 0 := by
  induction s with
  | start => rfl
  | gate _ _ _ _ _ ih | mul _ _ _ ih => simpa only [ambient,inputWire,Fin.cons_succ] using ih

namespace Rot

theorem ProperOnly.assemble {s : Net 5 m p g} (h : ProperOnly s)
    (port : Fin 9 → Bool × Fin m) (e : m = 5+p+g) :
    ProperOnly (Program.assemble s port e).steps := by
  subst m
  exact h

omit [CharZero F] in
theorem ProperOnly.pad {c : Program 5 9 p g} (h : ProperOnly c.steps)
    (hc : ∀ x : Vec 4 F, pairing x x = 1 → c.run (withOne x) = rotation x)
    (ha : p ≤ a) (hb : g ≤ b) : UnitQuadraticAt F a b := by
  have t : ∃ u : Program 5 9 p b, ProperOnly u.steps ∧
      ∀ x : Vec 4 F, pairing x x = 1 → u.run (withOne x) = rotation x := by
    induction b, hb using Nat.le_induction with
    | base => exact ⟨c,h,hc⟩
    | succ b _ ih =>
      obtain ⟨u,k,e⟩ := ih
      exact ⟨u.unusedGate 0,k.gate,fun x hx => (u.unusedGate_run 0 _).trans (e x hx)⟩
  suffices ∃ u : Program 5 9 a b, ProperOnly u.steps ∧
      ∀ x : Vec 4 F, pairing x x = 1 → u.run (withOne x) = rotation x by
    obtain ⟨u,k,e⟩ := this
    exact ⟨a,b,u,k.degree,k.count,rfl,e⟩
  induction a, ha using Nat.le_induction with
  | base => exact t
  | succ a _ ih =>
    obtain ⟨u,k,e⟩ := ih
    have r := u.steps.ambient_first
    exact ⟨u.unusedProduct 0,(k.mul ⟨_,r⟩ ⟨_,r⟩).assemble _ _,
      fun x hx => (u.unusedProduct_run 0 _).trans (e x hx)⟩

end Rot

theorem unitQuadratic_exact (F : Type*) [Field F] [CharZero F] (p g : ℕ) :
    UnitQuadraticAt F p g ↔ (9 ≤ p ∧ 11 ≤ g) ∨ (10 ≤ p ∧ 10 ≤ g) := by
  refine ⟨unitQuadratic_bounds,?_⟩
  rintro (⟨a,b⟩|⟨a,b⟩)
  · exact Rot.ProperOnly.pad (c := Witness.rotUnit9) Rot.unit9_proper
      Witness.rotUnit9_correct a b
  exact Rot.ProperOnly.pad (c := Witness.rotUnit10) Rot.unit10_proper
    Witness.rotUnit10_correct a b

end QuaternionComplexity
