import QuaternionComplexity.Pareto
import QuaternionComplexity.Addition
import QuaternionComplexity.Norm
import QuaternionComplexity.Square.Front
import QuaternionComplexity.Cross.Front

/-! Minimum total counts for the basic operations. -/
namespace QuaternionComplexity

theorem IsFront.optimalTotal {A : ℕ → ℕ → Prop} {P : List (ℕ × ℕ)} {n : ℕ} (h : IsFront A P)
    (lb : ∀ x ∈ P, n ≤ x.1 + x.2) (ub : ∃ x ∈ P, x.1 + x.2 = n) :
    OptimalTotal A n where
  lower := by
    intro p g ha
    obtain ⟨x,hx,hp,hg⟩ := h.covers p g ha
    exact (lb x hx).trans (Nat.add_le_add hp hg)
  attains := by
    obtain ⟨x,hx,he⟩ := ub
    exact ⟨_,_,h.realizes _ hx,he⟩

variable (F : Type*) [Field F]

theorem conjugation_0 : OptimalTotal (GeneralAt (conjQ (F := F))) 0 :=
  (conjugation_front F).optimalTotal (by simp) (by simp)

variable [CharZero F]

theorem addition_4 : OptimalTotal (GeneralAt (add (F := F))) 4 :=
  (addition_front F).optimalTotal (by simp) (by simp)

theorem normSq_7 : OptimalTotal (GeneralAt (normSq (F := F))) 7 :=
  (normSq_front F).optimalTotal (by simp) (by simp)

theorem dot3_5 : OptimalTotal (BilinearAt (dot (F := F) (n := 3))) 5 :=
  (dot3_front F).optimalTotal (by simp) (by simp)

theorem dot4_7 : OptimalTotal (BilinearAt (dot (F := F) (n := 4))) 7 :=
  (dot4_front F).optimalTotal (by simp) (by simp)

theorem square_11 : OptimalTotal (GeneralAt (square (F := F))) 11 :=
  (square_front F).optimalTotal (by simp) (by simp)

theorem cross_9 : OptimalTotal (BilinearAt (cross (F := F))) 9 :=
  (cross_front F).optimalTotal (by simp) (by simp)

theorem commutator_9 : OptimalTotal (BilinearAt (commutator (F := F))) 9 :=
  (commutator_front F).optimalTotal (by simp) (by simp)

end QuaternionComplexity
