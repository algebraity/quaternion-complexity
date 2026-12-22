import QuaternionComplexity.Residue.Symmetry

/-! Work in columns of the four test vectors. Sign changes and
sorting act simultaneously on all four. Only the zero and equality
tests on the rows are needed to recognize the allowed supports. -/
namespace QuaternionComplexity.R3
open Imag
abbrev Tag := Fin 7

def Pattern (x y u v : W) :=
  Twin x y u v ∨ Star (y-x) (u-x) (v-x) ∨ Star y u v ∨ Star x u v ∨ Star v x y ∨ Star u x y

def Distinct (x y u v : W) :=
  x ≠ 0 ∧ y ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ x ≠ y ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧ u ≠ v

instance (x y u v : W) : Decidable (Distinct x y u v) := by unfold Distinct;infer_instance

def Bad (x y u v : W) := Distinct x y u v ∧ Pattern x y u v

variable {x y u v : W} {i : Fin 4}

theorem turn_turn (i) (x : W) : turn i (turn i x) = x := by
  funext j;fin_cases i <;> fin_cases j <;> simp [turn]

theorem turn_ne (i) {x y : W} (h : x ≠ y) : turn i x ≠ turn i y := by
  intro e
  apply h
  rw [← turn_turn i x,e,turn_turn]

theorem turn_nz (i) {x : W} (h : x ≠ 0) : turn i x ≠ 0 := by
  have z : turn i 0 = 0 := by funext j;fin_cases i <;> fin_cases j <;> simp [turn]
  simpa only [z] using turn_ne i h

theorem Bad.turnAll (h : Bad x y u v) (i) : Bad (turn i x) (turn i y) (turn i u) (turn i v) := by
  obtain ⟨⟨a,b,c,d,e,f,g,j,k,l⟩,r⟩ := h
  refine ⟨⟨turn_nz i a,turn_nz i b,turn_nz i c,turn_nz i d,turn_ne i e,turn_ne i f,turn_ne i g,
    turn_ne i j,turn_ne i k,turn_ne i l⟩,?_⟩
  rcases r with h|h|h|h|h|h
  · exact .inl (h.move i)
  · exact .inr (.inl (by simpa only [turn_sub] using h.move i))
  · exact .inr (.inr (.inl (h.move i)))
  · exact .inr (.inr (.inr (.inl (h.move i))))
  · exact .inr (.inr (.inr (.inr (.inl (h.move i)))))
  exact .inr (.inr (.inr (.inr (.inr (h.move i)))))

def row (a b c d : W) (i : Fin 4) : W := ![a i,b i,c i,d i]

def Block (a b c d : W) :=
  Bad (row a b c d 0) (row a b c d 1) (row a b c d 2) (row a b c d 3)

namespace Block

theorem neg (h : Block x y u v) : Block (-x) y u v := Bad.turnAll h 0
theorem s₁ (h : Block x y u v) : Block y x u v := Bad.turnAll h 1
theorem s₂ (h : Block x y u v) : Block x u y v := Bad.turnAll h 2
theorem s₃ (h : Block x y u v) : Block x y v u := Bad.turnAll h 3

theorem sign {a : K} (ha : a ≠ 0) (h : Block (a • x) y u v) : Block x y u v := by
  rcases (show ∀ t : K, t ≠ 0 → t = 1 ∨ t = -1 by decide) a ha with rfl|rfl
  · simpa only [one_smul] using h
  rw [neg_one_smul] at h
  simpa only [neg_neg] using h.neg

theorem signs {a b c d : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h : Block (a • x) (b • y) (c • u) (d • v)) : Block x y u v := by
  have p := sign ha h
  have q := (sign hb p.s₁).s₁
  have r := (sign hc q.s₂.s₁).s₁.s₂
  exact (sign hd r.s₃.s₂.s₁).s₁.s₂.s₃

end Block

def col (t : Tag) : W :=
  ![![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],![1,1,0,0],![0,0,1,1],![1,1,1,1]] t

def Present (a b c d : Tag) := Block (col a) (col b) (col c) (col d)

namespace Present
variable {a b c d : Tag}

theorem left (h : Present a b c d) : Present (min a b) (max a b) c d := by
  rcases le_total a b with e|e
  · rw [min_eq_left e,max_eq_right e];exact h
  rw [min_eq_right e,max_eq_left e];exact Block.s₁ h

theorem mid (h : Present a b c d) : Present a (min b c) (max b c) d := by
  rcases le_total b c with e|e
  · rw [min_eq_left e,max_eq_right e];exact h
  rw [min_eq_right e,max_eq_left e];exact Block.s₂ h

theorem right (h : Present a b c d) : Present a b (min c d) (max c d) := by
  rcases le_total c d with e|e
  · rw [min_eq_left e,max_eq_right e];exact h
  rw [min_eq_right e,max_eq_left e];exact Block.s₃ h

theorem sorted (h : Present a b c d) :
    ∃ p q r s, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ Present p q r s := by
  refine ⟨_,_,_,_,?_,?_,?_,h.left.mid.right.left.mid.left⟩ <;> clear h <;>
    revert a b c d <;> decide +kernel

end Present
end QuaternionComplexity.R3
