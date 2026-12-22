import QuaternionComplexity.Eleven.Crowding

noncomputable section
namespace QuaternionComplexity.H
variable {n : ℕ} {d : Decomp n}

structure Paired (w : Label → ℕ) : Prop where
  a : w 0 = 2
  b : w 1 = 2
  c : w 2 = 2
  f : w 3 = 2
  middle : (w 4 = 1 ∧ w 5 = 1 ∧ w 6 = 1) ∨
    (w 4 = 1 ∧ w 5 = 0 ∧ w 6 = 2) ∨ (w 4 = 0 ∧ w 5 = 1 ∧ w 6 = 2)

namespace Frame

set_option maxHeartbeats 1000000 in
theorem paired (A : Frame d.a) (hn : n = 11) (h : Supply d.b 3) : Paired A.freq := by
  obtain ⟨ht,hl,hr,hs,hs',ho,ho',ho₂,ho₃,hp,hp',hp₂,hp₃⟩ := A.counts hn
  have h0 : A.freq 0 ≠ 3 := by
    intro hz
    have hl := A.four_pairs hn h 0 ![{1,4},{2},{3},{6}]
      ![A.f 1,A.f 2,A.f 3,row A.f 6] hz (by decide) (by decide)
    apply (show ¬ 4 ≤ 3 by decide)
    apply hl
    · intro i
      fin_cases i <;> simp <;> omega
    · intro i j hj
      fin_cases i <;> simp at hj
      · rcases hj with rfl|rfl
        · exact Inside.elem _ 1
        exact (Inside.elem _ 0).add (Inside.elem _ 1)
      all_goals subst j; exact Inside.elem _ 1
  have h1 : A.freq 1 ≠ 3 := by
    intro hz
    have hl := A.four_pairs hn h 1 ![{0,4},{2},{3},{6}]
      ![A.f 0,A.f 2,A.f 3,row A.f 6] hz (by decide) (by decide)
    apply (show ¬ 4 ≤ 3 by decide)
    apply hl
    · intro i
      fin_cases i <;> simp <;> omega
    · intro i j hj
      fin_cases i <;> simp at hj
      · rcases hj with rfl|rfl
        · exact Inside.elem _ 1
        exact (Inside.elem _ 1).add (Inside.elem _ 0)
      all_goals subst j; exact Inside.elem _ 1
  have h2 : A.freq 2 ≠ 3 := by
    intro hz
    have hl := A.four_pairs hn h 2 ![{3,5},{0},{1},{6}]
      ![A.f 3,A.f 0,A.f 1,row A.f 6] hz (by decide) (by decide)
    apply (show ¬ 4 ≤ 3 by decide)
    apply hl
    · intro i
      fin_cases i <;> simp <;> omega
    · intro i j hj
      fin_cases i <;> simp at hj
      · rcases hj with rfl|rfl
        · exact Inside.elem _ 1
        exact (Inside.elem _ 0).add (Inside.elem _ 1)
      all_goals subst j; exact Inside.elem _ 1
  have h3 : A.freq 3 ≠ 3 := by
    intro hz
    have hl := A.four_pairs hn h 3 ![{2,5},{0},{1},{6}]
      ![A.f 2,A.f 0,A.f 1,row A.f 6] hz (by decide) (by decide)
    apply (show ¬ 4 ≤ 3 by decide)
    apply hl
    · intro i
      fin_cases i <;> simp <;> omega
    · intro i j hj
      fin_cases i <;> simp at hj
      · rcases hj with rfl|rfl
        · exact Inside.elem _ 1
        exact (Inside.elem _ 1).add (Inside.elem _ 0)
      all_goals subst j; exact Inside.elem _ 1
  have h6 : A.freq 6 ≠ 3 := by
    intro hz
    have hl := A.four_pairs hn h 6 ![{0},{1},{2},{3}]
      A.f hz (by decide) (by decide)
    apply (show ¬ 4 ≤ 3 by decide)
    apply hl
    · intro i
      fin_cases i <;> simp <;> omega
    · intro i j hj
      fin_cases i <;> simp at hj <;> subst j <;> exact Inside.elem _ 1
  constructor <;> omega

end Frame
end QuaternionComplexity.H
