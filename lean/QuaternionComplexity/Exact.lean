import QuaternionComplexity.Pad
import QuaternionComplexity.Hom.Front
import QuaternionComplexity.Imag.Front
import QuaternionComplexity.Totals

/-! Closed tests for exact instruction counts with redundant work
permitted. The analogous results for multiplication, with and without
the live-column condition, are in Hamilton.Counts. -/
namespace QuaternionComplexity

variable (F : Type*) [Field F]

theorem conjugation_exact (p g : ℕ) : GeneralAt (conjQ (F := F)) p g :=
  general_upward _ (by decide) ((conjugation_front F).realizes (0,0) (by simp))
    (Nat.zero_le _) (Nat.zero_le _)

variable [CharZero F]

theorem addition_exact (p g : ℕ) :
    GeneralAt (add (F := F)) p g ↔
      4 ≤ g := by
  have h := addition_front F
  rw [h.iff_exact (general_upward _ (by decide))]
  simp

theorem normSq_exact (p g : ℕ) :
    GeneralAt (normSq (F := F)) p g ↔
      4 ≤ p ∧ 3 ≤ g := by
  have h := normSq_front F
  rw [h.iff_exact (general_upward _ (by decide))]
  simp

theorem dot3_exact (p g : ℕ) :
    BilinearAt (dot (F := F) (n := 3)) p g ↔
      3 ≤ p ∧ 2 ≤ g := by
  have h := dot3_front F
  rw [h.iff_exact (h.bilinear_upward (by simp))]
  simp

theorem dot4_exact (p g : ℕ) :
    BilinearAt (dot (F := F) (n := 4)) p g ↔
      4 ≤ p ∧ 3 ≤ g := by
  have h := dot4_front F
  rw [h.iff_exact (h.bilinear_upward (by simp))]
  simp

theorem square_exact (p g : ℕ) :
    GeneralAt (square (F := F)) p g ↔
      (6 ≤ p ∧ 5 ≤ g) ∨ (7 ≤ p ∧ 4 ≤ g) := by
  have h := square_front F
  rw [h.iff_exact (general_upward _ (by decide))]
  simp

theorem cross_exact (p g : ℕ) :
    BilinearAt (cross (F := F)) p g ↔
      (5 ≤ p ∧ 8 ≤ g) ∨ (6 ≤ p ∧ 3 ≤ g) := by
  have h := cross_front F
  rw [h.iff_exact (h.bilinear_upward (by simp))]
  simp

theorem commutator_exact (p g : ℕ) :
    BilinearAt (commutator (F := F)) p g ↔
      (5 ≤ p ∧ 8 ≤ g) ∨ (6 ≤ p ∧ 3 ≤ g) := by
  have h := commutator_front F
  rw [h.iff_exact (h.bilinear_upward (by simp))]
  simp

theorem imagProduct_exact (p g : ℕ) :
    BilinearAt (imagProduct (F := F)) p g ↔
      (6 ≤ p ∧ 13 ≤ g) ∨ (7 ≤ p ∧ 11 ≤ g) ∨ (8 ≤ p ∧ 8 ≤ g) ∨ (9 ≤ p ∧ 5 ≤ g) := by
  have h := imagProduct_front F
  rw [h.iff_exact (h.bilinear_upward (by simp))]
  simp

theorem unitRotation_exact (p g : ℕ) :
    UnitRotationAt F p g ↔
      (9 ≤ p ∧ 11 ≤ g) ∨ (10 ≤ p ∧ 10 ≤ g) := by
  have h := unitRotation_front F
  rw [h.iff_exact (unitRotation_upward F)]
  simp

theorem rotation_exact (p g : ℕ) :
    GeneralAt (rotation (F := F)) p g ↔
      (9 ≤ p ∧ 15 ≤ g) ∨ (10 ≤ p ∧ 12 ≤ g) := by
  have h := rotation_front F
  rw [h.iff_exact (general_upward _ (by decide))]
  simp

theorem homRotation_exact (p g : ℕ) :
    HomRotationAt F p g ↔
      (9 ≤ p ∧ 15 ≤ g) ∨ (10 ≤ p ∧ 12 ≤ g) := by
  have h := homRotation_front F
  rw [h.iff_exact (homRotation_upward F)]
  simp

end QuaternionComplexity
