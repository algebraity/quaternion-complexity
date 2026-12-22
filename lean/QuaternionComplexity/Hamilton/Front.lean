import QuaternionComplexity.Eight.Sharp
import QuaternionComplexity.Slice.Sharp
import QuaternionComplexity.Residue.Sharp
import QuaternionComplexity.High.Tail

/-! The full Pareto front for quaternion multiplication in the
separated dyadic circuit model. The lower bound covers redundant
products, including products with zero output columns. -/
namespace QuaternionComplexity
open Witness

variable {F : Type*} [Field F] [CharZero F] {p g : ℕ}

theorem hamilton_low_cover (h : BilinearAt (hamilton (F := F)) p g) (hp : p ≤ 11) :
    (8 ≤ p ∧ 25 ≤ g) ∨ (9 ≤ p ∧ 23 ≤ g) ∨
    (10 ≤ p ∧ 21 ≤ g) ∨ (11 ≤ p ∧ 19 ≤ g) := by
  obtain ⟨n,l,r,q,hl,hr,hn,hg,d,s⟩ := H.budget h
  have lo := H.rank d
  by_cases h8 : n = 8
  · subst n
    have := H.seven_gates (d := d) s.left
    omega
  have := H.sharp9 s hl hr
  have := H.sharp10 s hl hr
  have := H.sharp11 s hl hr
  omega

/-- Every Pareto point, with product count followed by linear gates. -/
theorem hamilton_front (F : Type*) [Field F] [CharZero F] :
    IsFront (BilinearAt (hamilton (F := F)))
      [(8,25),(9,23),(10,21),(11,19),(12,16),(15,15),(16,12)] where
  realizes := by
    simp [mul8_attains F,mul9_attains F,mul10_attains F,mul11_attains F,
      mul12_attains F,mul15_attains F,mul16_attains F]
  covers := by
    intro p g h
    simp
    rcases le_or_gt 12 p with hp|hp
    · have := hamilton_high_cover h hp
      omega
    have := hamilton_low_cover h (by omega)
    omega
  minimal := by simp

theorem hamilton_live_front (F : Type*) [Field F] [CharZero F] :
    IsFront (BilinearLiveAt (hamilton (F := F)))
      [(8,25),(9,23),(10,21),(11,19),(12,16),(15,15),(16,12)] where
  realizes := by
    simp [(hamilton_8 F).realizes,(hamilton_9 F).realizes,(hamilton_10 F).realizes,
      (hamilton_11 F).realizes,(hamilton_12 F).realizes,(hamilton_15 F).realizes,
      (hamilton_16 F).realizes]
  covers := fun _ _ h => (hamilton_front F).covers _ _ h.feasible
  minimal := (hamilton_front F).minimal

/-- A direct decision criterion for simultaneous upper budgets. -/
theorem hamilton_iff_budget (F : Type*) [Field F] [CharZero F] (m k : ℕ) :
    (∃ p g, BilinearAt (hamilton (F := F)) p g ∧ p ≤ m ∧ g ≤ k) ↔
      (8 ≤ m ∧ 25 ≤ k) ∨ (9 ≤ m ∧ 23 ≤ k) ∨ (10 ≤ m ∧ 21 ≤ k) ∨ (11 ≤ m ∧ 19 ≤ k) ∨
      (12 ≤ m ∧ 16 ≤ k) ∨ (15 ≤ m ∧ 15 ≤ k) ∨ (16 ≤ m ∧ 12 ≤ k) := by
  rw [(hamilton_front F).iff_budget]
  simp

/-- These are the only two ways to attain the minimum total. -/
theorem hamilton_at_28 (F : Type*) [Field F] [CharZero F] (p g : ℕ) :
    BilinearAt (hamilton (F := F)) p g ∧ p+g = 28 ↔
      (p = 12 ∧ g = 16) ∨ (p = 16 ∧ g = 12) := by
  constructor
  · rintro ⟨h,e⟩
    have := (hamilton_iff_budget F p g).mp ⟨_,_,h,le_rfl,le_rfl⟩
    omega
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨mul12_attains F,rfl⟩
  exact ⟨mul16_attains F,rfl⟩

end QuaternionComplexity
