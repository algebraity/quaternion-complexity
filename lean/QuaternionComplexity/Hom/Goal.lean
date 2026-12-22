import QuaternionComplexity.Hom.Data

/-! Quadratic output coefficients in the ternary field. -/
namespace QuaternionComplexity.Hom
open Imag Rot Finset

def target (i : Fin 9) : Q :=
  ![![1,1,-1,-1,0,0,0,0,0,0],
    ![0,0,0,0,0,0,1,-1,0,0],
    ![0,0,0,0,0,-1,0,0,-1,0],
    ![0,0,0,0,0,0,-1,-1,0,0],
    ![1,-1,1,-1,0,0,0,0,0,0],
    ![0,0,0,0,1,0,0,0,0,-1],
    ![0,0,0,0,0,1,0,0,-1,0],
    ![0,0,0,0,-1,0,0,0,0,-1],
    ![1,-1,-1,1,0,0,0,0,0,0]] i

def tags : Finset ℕ := {16,20,32}

theorem target_reduce (i : Fin 9) : Reduce (coeff (goal i)) (target i) := by
  have e : ∀ i : Fin 9, ∀ j : Fin 10, ((coeff (goal i) j).num : K) = target i j ∧
      (((coeff (goal i) j).num : ℤ) : ℚ) = coeff (goal i) j := by decide +kernel
  intro j
  exact ⟨_,1,by simp,by simpa using (e i j).2.symm,(e i j).1⟩

variable {u : Signal} {j : Fin 9}

theorem Shows.reduced (h : Shows u j) :
    quadK u = Hom.target j ∨ quadK u = -Hom.target j := by
  rcases h with rfl|rfl
  · exact .inl (funext fun i => red_eq (target_reduce j i))
  right
  funext i
  rw [quadK,coeff_neg]
  exact red_eq (target_reduce j i).neg

theorem Shows.diag (h : Shows u j) : label (D u) = label (Hom.diag (Hom.target j)) := by
  rw [D]
  rcases h.reduced with e|e
  · rw [e]
  have hn : Hom.diag (-Hom.target j) = -Hom.diag (Hom.target j) := by funext i;fin_cases i <;> rfl
  rw [e,hn,neg_label (.inr rfl)]

theorem Shows.tag (h : Shows u j) : label (D u) = 0 ∨ label (D u) ∈ tags := by
  rw [h.diag]
  exact (show ∀ j, label (Hom.diag (Hom.target j)) = 0 ∨ label (Hom.diag (Hom.target j)) ∈ tags by
    decide +kernel) j

def corner : Fin 3 → Fin 9 := ![0,4,8]

theorem tags_eq : ∀ i ∈ tags, ∃ j, label (diag (target (corner j))) = i := by decide +kernel

end QuaternionComplexity.Hom
