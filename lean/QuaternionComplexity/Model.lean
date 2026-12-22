import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Unit cost dyadic circuits. The design generalizes StudioPentarnion.Dyadic.
A wire index is always bounded by the number of wires *before* the gate.
New wires are prepended. A sign can be absorbed in the following gate,
the product's outgoing edges, or a final signed port. A unary scaling is
one gate on a repeated input, see double and halve below. -/
namespace QuaternionComplexity

abbrev Vec (n : ℕ) (F : Type*) := Fin n → F

inductive Weight where
  | pos | neg | twice | negTwice | half | negHalf
  deriving DecidableEq

variable {a b d m n p g l r o : ℕ} {F : Type*} [Field F]

def Weight.act (w : Weight) (x : F) : F :=
  match w with
  | .pos => x
  | .neg => -x
  | .twice => 2*x
  | .negTwice => -(2*x)
  | .half => x/2
  | .negHalf => -(x/2)

def signed (negative : Bool) (x : F) : F := if negative then -x else x

inductive Stage (n : ℕ) : ℕ → Type where
  | axes : Stage n n
  | gate {m : ℕ} (prev : Stage n m) (a : Weight) (i : Fin m)
      (b : Weight) (j : Fin m) : Stage n (m+1)

def Stage.run (x : Vec n F) : {m : ℕ} → Stage n m → Vec m F
  | _, .axes => x
  | _, .gate prev a i b j =>
    let v := Stage.run x prev
    Fin.cons (a.act (v i) + b.act (v j)) v

theorem Stage.double (s : Stage n m) (x : Vec n F) (i : Fin m) :
    (s.gate .pos i .pos i).run x 0 = 2 * s.run x i := by
  simp [Stage.run, Weight.act, two_mul]

theorem Stage.halve [CharZero F] (s : Stage n m) (x : Vec n F) (i : Fin m) :
    (s.gate .pos i .negHalf i).run x 0 = s.run x i / 2 := by
  simp only [Stage.run, Fin.cons_zero, Weight.act]
  ring

/-- Separated bilinear program. The last four parameters count the
left gates, right gates, products and output gates, respectively. -/
structure Circuit (a b d l r p o : ℕ) where
  left : Stage a (a+l)
  right : Stage b (b+r)
  products : Fin p → Fin (a+l) × Fin (b+r)
  output : Stage p (p+o)
  ports : Fin d → Bool × Fin (p+o)

def Circuit.gates (_ : Circuit a b d l r p o) := l + r + o
def Circuit.cost (c : Circuit a b d l r p o) := p + c.gates

def Circuit.expand (c : Circuit a b d l r p o) (t : Vec p F) (k : Fin d) : F :=
  let q := c.ports k
  if q.1 then -(c.output.run t q.2) else c.output.run t q.2

def Circuit.run (c : Circuit a b d l r p o) (x : Vec a F) (y : Vec b F) : Vec d F :=
  let u := c.left.run x
  let v := c.right.run y
  c.expand fun i => u (c.products i).1 * v (c.products i).2

def axis (i : Fin n) (j : Fin n) : F := if i = j then 1 else 0

/-- This is the used-column convention for an exact product count. -/
def Circuit.live (c : Circuit a b d l r p o) : Prop :=
  ∀ i, ∃ k, c.expand (axis i : Vec p ℚ) k ≠ 0

def Circuit.active (c : Circuit a b d l r p o) : Prop :=
  ∀ i, (∃ j, c.left.run (axis j : Vec a ℚ) (c.products i).1 ≠ 0) ∧
    (∃ j, c.right.run (axis j : Vec b ℚ) (c.products i).2 ≠ 0)

/-- General division-free straight-line program. Products may use any two
earlier wires, including products and sums of mixed degrees. The indices
are current width, number of products and number of linear gates. -/
inductive Net (n : ℕ) : ℕ → ℕ → ℕ → Type where
  | start : Net n n 0 0
  | gate {m p g : ℕ} (prev : Net n m p g) (a : Weight) (i : Fin m)
      (b : Weight) (j : Fin m) : Net n (m+1) p (g+1)
  | mul {m p g : ℕ} (prev : Net n m p g) (i j : Fin m) : Net n (m+1) (p+1) g

def Net.run (x : Vec n F) : {m p g : ℕ} → Net n m p g → Vec m F
  | _, _, _, .start => x
  | _, _, _, .gate prev a i b j =>
    let v := Net.run x prev
    Fin.cons (a.act (v i) + b.act (v j)) v
  | _, _, _, .mul prev i j =>
    let v := Net.run x prev
    Fin.cons (v i * v j) v

structure Program (n d p g : ℕ) where
  steps : Net n (n+p+g) p g
  ports : Fin d → Bool × Fin (n+p+g)

def Program.run (c : Program n d p g) (x : Vec n F) (k : Fin d) : F :=
  signed (c.ports k).1 (c.steps.run x (c.ports k).2)

def Program.cost (_ : Program n d p g) := p + g

/-- Feasibility at *exactly* the given counts, including redundant work. -/
def BilinearAt (f : Vec a F → Vec b F → Vec d F) (p g : ℕ) : Prop :=
  ∃ l r o, ∃ c : Circuit a b d l r p o, c.gates = g ∧ ∀ x y, c.run x y = f x y

def GeneralAt (f : Vec n F → Vec d F) (p g : ℕ) : Prop :=
  ∃ c : Program n d p g, ∀ x, c.run x = f x

/-- A front describes the full region of achievable upper budgets.
Redundancy of the list is ruled out by the minimality condition. -/
structure IsFront (atCost : ℕ → ℕ → Prop) (points : List (ℕ × ℕ)) : Prop where
  realizes : ∀ x ∈ points, atCost x.1 x.2
  covers : ∀ p g, atCost p g → ∃ x ∈ points, x.1 ≤ p ∧ x.2 ≤ g
  minimal : ∀ x ∈ points, ∀ y ∈ points, x.1 ≤ y.1 → x.2 ≤ y.2 → x = y

theorem IsFront.iff_budget {A : ℕ → ℕ → Prop} {P : List (ℕ × ℕ)} (h : IsFront A P)
    (m k : ℕ) : (∃ p g, A p g ∧ p ≤ m ∧ g ≤ k) ↔ ∃ x ∈ P, x.1 ≤ m ∧ x.2 ≤ k := by
  constructor
  · rintro ⟨p,g,hA,hp,hg⟩
    obtain ⟨x,hx,h₁,h₂⟩ := h.covers p g hA
    exact ⟨x,hx,h₁.trans hp,h₂.trans hg⟩
  · rintro ⟨x,hx,h₁,h₂⟩
    exact ⟨_,_,h.realizes x hx,h₁,h₂⟩

end QuaternionComplexity
