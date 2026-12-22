import QuaternionComplexity.Model
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Basic.Real.Basic

/-! Dyadic straight-line programs with divisions. A program has the gates and products of
`Net`, and two more instructions: a quotient `y / z` of two earlier wires and a reciprocal
`1 / z` of one earlier wire. Each quotient or reciprocal counts as one division. New wires
are prepended, as in `Net`.

The semantics is over rational functions. A program on `n` inputs runs in the field
`RatFun n F` of fractions of the polynomial ring in `n` variables over `F`, with the
variables as inputs. It is defined there when every divisor is a nonzero rational function,
and it computes a target when its outputs equal the target as rational functions. -/
namespace QuaternionComplexity

open MvPolynomial

/-- A dyadic straight-line program with divisions. The indices are the current width, the
number of products, the number of linear gates and the number of divisions. -/
inductive DivNet (n : ℕ) : ℕ → ℕ → ℕ → ℕ → Type where
  | start : DivNet n n 0 0 0
  | gate {m p g D : ℕ} (prev : DivNet n m p g D) (a : Weight) (i : Fin m) (b : Weight)
      (j : Fin m) : DivNet n (m + 1) p (g + 1) D
  | mul {m p g D : ℕ} (prev : DivNet n m p g D) (i j : Fin m) : DivNet n (m + 1) (p + 1) g D
  | div {m p g D : ℕ} (prev : DivNet n m p g D) (i j : Fin m) : DivNet n (m + 1) p g (D + 1)
  | inv {m p g D : ℕ} (prev : DivNet n m p g D) (j : Fin m) : DivNet n (m + 1) p g (D + 1)

variable {n d m p g D : ℕ} {F : Type*} [Field F]

/-- The values of all wires. In a field, division by zero gives zero, so the values are
always defined; `DivNet.Defined` records that no divisor is zero. -/
def DivNet.run (x : Vec n F) : {m p g D : ℕ} → DivNet n m p g D → Vec m F
  | _, _, _, _, .start => x
  | _, _, _, _, .gate prev a i b j =>
    let v := DivNet.run x prev
    Fin.cons (a.act (v i) + b.act (v j)) v
  | _, _, _, _, .mul prev i j =>
    let v := DivNet.run x prev
    Fin.cons (v i * v j) v
  | _, _, _, _, .div prev i j =>
    let v := DivNet.run x prev
    Fin.cons (v i / v j) v
  | _, _, _, _, .inv prev j =>
    let v := DivNet.run x prev
    Fin.cons (v j)⁻¹ v

/-- Every divisor of the program is nonzero on the inputs `x`. -/
def DivNet.Defined (x : Vec n F) : {m p g D : ℕ} → DivNet n m p g D → Prop
  | _, _, _, _, .start => True
  | _, _, _, _, .gate prev _ _ _ _ => prev.Defined x
  | _, _, _, _, .mul prev _ _ => prev.Defined x
  | _, _, _, _, .div prev _ j => prev.Defined x ∧ prev.run x j ≠ 0
  | _, _, _, _, .inv prev j => prev.Defined x ∧ prev.run x j ≠ 0

/-- A program with `p` products, `g` linear gates, `D` divisions and `d` signed output
ports. -/
structure DivProgram (n d p g D : ℕ) where
  steps : DivNet n (n + p + g + D) p g D
  ports : Fin d → Bool × Fin (n + p + g + D)

/-- The outputs of a program. -/
def DivProgram.run (c : DivProgram n d p g D) (x : Vec n F) (k : Fin d) : F :=
  signed (c.ports k).1 (c.steps.run x (c.ports k).2)

/-- The number of operations: products, linear gates and divisions. -/
def DivProgram.cost (_ : DivProgram n d p g D) : ℕ := p + g + D

variable (n F) in
/-- The field of rational functions in `n` variables over `F`. -/
abbrev RatFun := FractionRing (MvPolynomial (Fin n) F)

variable (n F) in
/-- The variables, as elements of the field of rational functions. -/
noncomputable def vars : Vec n (RatFun n F) :=
  fun i => algebraMap (MvPolynomial (Fin n) F) (RatFun n F) (X i)

/-- A program computes `f` with exactly `p` products, `g` linear gates and `D` divisions:
it is defined on the variables, and its outputs equal `f` of the variables as rational
functions. -/
def DivisionAt (f : Vec n (RatFun n F) → Vec d (RatFun n F)) (p g D : ℕ) : Prop :=
  ∃ c : DivProgram n d p g D, c.steps.Defined (vars n F) ∧ c.run (vars n F) = f (vars n F)

/-- The least total `p + g + D` over the feasible counts is `k`. -/
structure OptimalDivTotal (A : ℕ → ℕ → ℕ → Prop) (k : ℕ) : Prop where
  lower : ∀ p g D, A p g D → k ≤ p + g + D
  attains : ∃ p g D, A p g D ∧ p + g + D = k

/-! ### Values reached by a program

The lower bounds track the set of wire values. A linear gate adds a real linear combination of
two values, and a product, quotient or reciprocal adds a value obtained from two values, where
the constant `1` may serve as the numerator. -/

section Reach

variable {K : Type*} [Field K]

/-- `w` is a product or a quotient of elements of `V`, where the numerator may also be `1`.
The divisor of a quotient is nonzero. -/
def NonscalarStep (V : Set K) (w : K) : Prop :=
  ∃ y ∈ insert 1 V, ∃ z ∈ V, w = y * z ∨ (z ≠ 0 ∧ w = y / z)

/-- Each output of a program is a wire value or its negative. -/
theorem DivProgram.run_mem (c : DivProgram n d p g D) (x : Vec n K) (k : Fin d) :
    ∃ w ∈ Set.range (c.steps.run x), c.run x k = w ∨ c.run x k = -w := by
  refine ⟨_, Set.mem_range_self (c.ports k).2, ?_⟩
  unfold DivProgram.run signed
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

variable [Algebra ℝ K]

/-- `w` is a real linear combination of two elements of `V`. -/
def GateStep (V : Set K) (w : K) : Prop :=
  ∃ y ∈ V, ∃ z ∈ V, ∃ α β : ℝ, w = α • y + β • z

theorem Weight.act_eq_smul (a : Weight) (y : K) : ∃ α : ℝ, a.act y = α • y := by
  cases a
  · exact ⟨1, by simp [Weight.act]⟩
  · exact ⟨-1, by simp [Weight.act]⟩
  · exact ⟨2, by simp [Weight.act, Algebra.smul_def, map_ofNat]⟩
  · exact ⟨-2, by simp [Weight.act, Algebra.smul_def, map_ofNat]⟩
  · exact ⟨1 / 2, by simp [Weight.act, Algebra.smul_def, map_ofNat, div_eq_inv_mul]⟩
  · exact ⟨-(1 / 2), by simp [Weight.act, Algebra.smul_def, map_ofNat, div_eq_inv_mul]⟩

/-- Induction over the wires of a program. A property of the set of values, the number of
products and divisions, and the number of gates, that holds for the inputs and survives each
step, holds for the whole program. -/
theorem DivNet.reach (I : Set K → ℕ → ℕ → Prop) (x : Vec n K) (h0 : I (Set.range x) 0 0)
    (hg : ∀ V a b w, I V a b → GateStep V w → I (insert w V) a (b + 1))
    (hn : ∀ V a b w, I V a b → NonscalarStep V w → I (insert w V) (a + 1) b) :
    ∀ {m p g D : ℕ} (c : DivNet n m p g D), c.Defined x → I (Set.range (c.run x)) (p + D) g
  | _, _, _, _, .start, _ => h0
  | _, _, _, _, .gate prev a i b j, hd => by
    simp only [DivNet.run, Fin.range_cons]
    refine hg _ _ _ _ (DivNet.reach I x h0 hg hn prev hd) ?_
    obtain ⟨α, hα⟩ := a.act_eq_smul (prev.run x i)
    obtain ⟨β, hβ⟩ := b.act_eq_smul (prev.run x j)
    exact ⟨_, Set.mem_range_self i, _, Set.mem_range_self j, α, β, by rw [hα, hβ]⟩
  | _, _, _, _, .mul prev i j, hd => by
    simp only [DivNet.run, Fin.range_cons]
    rw [Nat.add_right_comm]
    exact hn _ _ _ _ (DivNet.reach I x h0 hg hn prev hd)
      ⟨_, Set.mem_insert_of_mem _ (Set.mem_range_self i), _, Set.mem_range_self j, Or.inl rfl⟩
  | _, _, _, _, .div prev i j, hd => by
    simp only [DivNet.run, Fin.range_cons]
    exact hn _ _ _ _ (DivNet.reach I x h0 hg hn prev hd.1)
      ⟨_, Set.mem_insert_of_mem _ (Set.mem_range_self i), _, Set.mem_range_self j,
        Or.inr ⟨hd.2, rfl⟩⟩
  | _, _, _, _, .inv prev j, hd => by
    simp only [DivNet.run, Fin.range_cons]
    exact hn _ _ _ _ (DivNet.reach I x h0 hg hn prev hd.1)
      ⟨1, Set.mem_insert _ _, _, Set.mem_range_self j, Or.inr ⟨hd.2, by rw [one_div]⟩⟩

end Reach

end QuaternionComplexity
