import QuaternionComplexity.Shape.Solution

/-! A packed multiset of labels is a base-16 integer, one digit per
direction. Every terminal placement supplies a checked change of
coordinates to one such integer. -/
namespace QuaternionComplexity.Shape
open Imag Finset

variable {n N i : ℕ} {a : Labels n} {w : Weights N} {m u : ℕ}

def fieldAt (d t i : ℕ) := (t >>> (d*i)) % 2^d
def six (t i : ℕ) := fieldAt 6 t i

structure Book where
  size : ℕ
  text : ℕ

def Book.action (t : Book) (i : ℕ) := six (fieldAt 246 t.text i)
def Book.bag (t : Book) (i : ℕ) := fieldAt 164 t.text i

def record (a : Labels n) := ∑ j, 2^(4*a j)
def weighted (w : Weights N) (v : Labels N) := ∑ j, w j * 2^(4*v j)
def Occurs (n m : ℕ) := ∃ a : Labels n, Admits a ∧ record a = m
def Listed (n : ℕ) (t : Book) := ∃ i < t.size, Occurs n (t.bag i)

theorem record_eq (v : Labels N) (f : Fin n → Fin N) :
    record (v ∘ f) = weighted (weight f) v := by
  rw [record,← sum_fiberwise univ f,weighted]
  refine sum_congr rfl fun j _ => sum_const_nat ?_
  intro i h
  simp only [Function.comp_apply,(mem_filter.mp h).2]

def Change (f : ℕ → ℕ) := ∀ {n} {a : Labels n}, Admits a → Admits (f ∘ a)
def Book.Good (t : Book) := ∀ i < t.size, Change (t.action i)

theorem Admits.small (h : Admits a) (i) : a i < 41 := by
  obtain ⟨_,_,rfl⟩ := h
  exact R3.lab_lt _

theorem Change.transfer {f g} (h : Change f) (e : ∀ i : Fin 41, f i = g i) :
    Change g := by
  intro n a ha
  have eq : f ∘ a = g ∘ a := funext fun i => e ⟨_,ha.small i⟩
  rw [← eq];exact h ha

theorem Change.thenDo {f g} (h : Change f) (k : Change g) : Change (g ∘ f) :=
  fun ha => k (h ha)

def StepsOk (gen : Fin 4 → ℕ) :=
  ∀ (i : Fin 4) (x : W), six (gen i) (label x) = label (R3.turn i x)

theorem steps_ok {gen} (h : StepsOk gen) (i) : Change (six (gen i)) := by
  rintro n _ ⟨f,r,rfl⟩
  exact ⟨_,r.move i,funext fun j => h i (f j)⟩

def letter (u i : ℕ) := Fin.ofNat 4 (fieldAt 10 u i % 4)

def Follows (gen : Fin 4 → ℕ) (t : Book) (u : ℕ) :=
  (∀ j : Fin 41, t.action 0 j = j) ∧
  ∀ i : Fin t.size, 0 < i.val →
    fieldAt 10 u i.val / 4 < i.val ∧
    ∀ j : Fin 41, t.action i j =
      six (gen (letter u i)) (t.action (fieldAt 10 u i.val / 4) j)

theorem follows {gen t} (h : StepsOk gen) (f : Follows gen t u) : t.Good := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases h0 : i = 0
    · subst i
      exact Change.transfer (f := id) (fun h => h) (fun j => (f.1 j).symm)
    obtain ⟨lt,eq⟩ := f.2 ⟨_,hi⟩ (Nat.pos_of_ne_zero h0)
    exact Change.transfer (Change.thenDo (ih _ lt (lt.trans hi)) (steps_ok h (letter u i)))
      (fun j => (eq j).symm)

def accept (t b : Book) (w : Weights N) (v : Labels N) (c : ℕ) : Bool :=
  decide (c%256 < t.size) && decide (c/256 < b.size) &&
    weighted w (t.action (c%256) ∘ v) == b.bag (c/256)

theorem accept_sound {f : Fin n → Fin N} {v : Labels N} {c : ℕ} {t b}
    (ht : t.Good) (hw : w = weight f) (h : Admits (v ∘ f))
    (e : accept t b w v c) : Listed n b := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  refine ⟨_,e.1.2,_,ht _ e.1.1 h,?_⟩
  rw [← e.2,hw]
  exact record_eq (t.action _ ∘ v) f

end QuaternionComplexity.Shape
