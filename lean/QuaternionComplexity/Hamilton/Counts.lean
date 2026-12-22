import QuaternionComplexity.Pareto
import QuaternionComplexity.Hamilton.Front

/-! Pointwise versions of the Pareto and exact-count theorems.
Both conventions require at least eight products. -/
namespace QuaternionComplexity

/-- The least gate count when redundant products are allowed, for p ≥ 8. -/
def hamiltonGates (p : ℕ) : ℕ :=
  if p < 12 then 41 - 2*p else if p < 15 then 16 else if p < 16 then 15 else 12

/-- The least gate count when every product has a nonzero output column, for p ≥ 8. -/
def hamiltonLiveGates (p : ℕ) : ℕ :=
  if p < 12 then 41 - 2*p else if p = 12 then 16 else if p < 16 then 30 - p else p - 4

variable (F : Type*) [Field F] [CharZero F]

theorem hamilton_pareto_iff (p g : ℕ) :
    ParetoOptimal (BilinearAt (hamilton (F := F))) p g ↔
      (p,g) ∈ [(8,25),(9,23),(10,21),(11,19),(12,16),(15,15),(16,12)] :=
  ((hamilton_front F).mem_iff p g).symm

theorem hamilton_live_min (p : ℕ) (hp : 8 ≤ p) :
    IsGateMin (BilinearLiveAt (hamilton (F := F))) p (hamiltonLiveGates p) := by
  by_cases h : 16 ≤ p
  · rw [show hamiltonLiveGates p = p - 4 by unfold hamiltonLiveGates; split_ifs <;> omega]
    exact hamilton_tail F p h
  interval_cases p
  · exact hamilton_8 F
  · exact hamilton_9 F
  · exact hamilton_10 F
  · exact hamilton_11 F
  · exact hamilton_12 F
  · exact hamilton_13 F
  · exact hamilton_14 F
  · exact hamilton_15 F

theorem hamilton_live_iff (p g : ℕ) :
    BilinearLiveAt (hamilton (F := F)) p g ↔ 8 ≤ p ∧ hamiltonLiveGates p ≤ g := by
  constructor
  · intro h
    have hp := hamilton_min_products h.feasible
    exact ⟨hp,(hamilton_live_min F p hp).least _ h⟩
  rintro ⟨hp,hg⟩
  exact (hamilton_live_min F p hp).realizes.raise_gates (by omega) hg

theorem hamilton_exact (p g : ℕ) :
    BilinearAt (hamilton (F := F)) p g ↔ 8 ≤ p ∧ hamiltonGates p ≤ g := by
  have h : BilinearAt (hamilton (F := F)) p g ↔
      ∃ m k, BilinearAt (hamilton (F := F)) m k ∧ m ≤ p ∧ k ≤ g := by
    constructor
    · exact fun a => ⟨_,_,a,le_rfl,le_rfl⟩
    rintro ⟨m,k,a,hm,hk⟩
    have := hamilton_min_products a
    exact a.raise_counts (by omega) hm hk
  rw [h,hamilton_iff_budget]
  unfold hamiltonGates
  split_ifs <;> omega

theorem hamilton_gate_min (p : ℕ) (hp : 8 ≤ p) :
    IsGateMin (BilinearAt (hamilton (F := F))) p (hamiltonGates p) :=
  ⟨(hamilton_exact F p _).mpr ⟨hp,le_rfl⟩,fun _ h => ((hamilton_exact F _ _).mp h).2⟩

end QuaternionComplexity
