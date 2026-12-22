import QuaternionComplexity.Rank
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-! Division-free programs with zero constant terms.
Interpret the whole program over the rational polynomial ring, then
project to its homogeneous parts of degrees one and two. In particular a
product of wires of arbitrarily high degree contributes one product of
linear forms to the quadratic part. -/
noncomputable section
namespace QuaternionComplexity
open MvPolynomial

abbrev Pol (n : ℕ) := MvPolynomial (Fin n) ℚ
abbrev Form (n : ℕ) := Vec n ℚ →ₗ[ℚ] ℚ
abbrev Fn (n : ℕ) := Vec n ℚ → ℚ
variable {n m p g d : ℕ} {F : Type*} [Field F]

def line (x : Vec n ℚ) : Pol n →+* Polynomial ℚ :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (x i) * Polynomial.X)

def part (k : ℕ) (u : Pol n) : Fn n := fun x => (line x u).coeff k
abbrev lin (u : Pol n) := part 1 u
abbrev quad (u : Pol n) := part 2 u

variable {u v : Pol n}

@[simp] theorem part_add (k : ℕ) (u v : Pol n) : part k (u+v) = part k u + part k v := by
  funext x
  simp [part]

@[simp] theorem part_sub (k : ℕ) (u v : Pol n) : part k (u-v) = part k u - part k v := by
  funext x
  simp [part]

@[simp] theorem part_neg (k : ℕ) (u : Pol n) : part k (-u) = -part k u := by
  funext x
  simp [part]

@[simp] theorem part_scale (k : ℕ) (a : ℚ) (u : Pol n) :
    part k (C a * u) = a • part k u := by
  funext x
  simp [part,line,Polynomial.coeff_C_mul]

@[simp] theorem lin_add (u v : Pol n) : lin (u+v) = lin u + lin v := part_add 1 u v
@[simp] theorem lin_sub (u v : Pol n) : lin (u-v) = lin u - lin v := part_sub 1 u v
@[simp] theorem lin_neg (u : Pol n) : lin (-u) = -lin u := part_neg 1 u
@[simp] theorem lin_scale (a : ℚ) (u : Pol n) : lin (C a * u) = a • lin u := part_scale 1 a u
@[simp] theorem quad_add (u v : Pol n) : quad (u+v) = quad u + quad v := part_add 2 u v
@[simp] theorem quad_sub (u v : Pol n) : quad (u-v) = quad u - quad v := part_sub 2 u v
@[simp] theorem quad_neg (u : Pol n) : quad (-u) = -quad u := part_neg 2 u
@[simp] theorem quad_scale (a : ℚ) (u : Pol n) : quad (C a * u) = a • quad u := part_scale 2 a u

@[simp] theorem lin_X (i : Fin n) : lin (X i) = fun x : Vec n ℚ => x i := by
  funext x
  simp [lin,part,line]

@[simp] theorem quad_X (i : Fin n) : quad (X i) = 0 := by
  funext x
  simp [quad,part,line]

theorem line_const (u : Pol n) (x : Vec n ℚ) :
    (line x u).coeff 0 = constantCoeff u := by
  induction u using MvPolynomial.induction_on with
  | C a => simp [line]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i _ => simp [line,← mul_assoc]

private theorem linLinear (u : Pol n) : IsLinearMap ℚ (lin u) := by
  induction u using MvPolynomial.induction_on with
  | C a => constructor <;> intros <;> simp [part,lin,line]
  | add p q hp hq =>
    constructor
    · intro x y
      change lin (p+q) (x+y) = _
      rw [show lin (p+q) = lin p + lin q from part_add 1 p q]
      simp only [Pi.add_apply, hp.map_add, hq.map_add]
      ring
    · intro c x
      rw [show lin (p+q) = lin p + lin q from part_add 1 p q]
      simp [hp.map_smul,hq.map_smul,mul_add]
  | mul_X p i _ =>
    have eq (x : Vec n ℚ) : lin (p * X i) x = constantCoeff p * x i := by
      unfold lin part
      rw [map_mul,show line x (X i) = Polynomial.C (x i) * Polynomial.X from
        eval₂Hom_X' _ _ _, ← mul_assoc,Polynomial.coeff_mul_X,Polynomial.coeff_mul_C,line_const]
    constructor
    · intro x y
      simp [eq, mul_add]
    · intro c x
      simp [eq, mul_left_comm]

def first (u : Pol n) : Form n := (linLinear u).mk' (lin u)

@[simp] theorem first_apply (u : Pol n) (x : Vec n ℚ) : first u x = lin u x := rfl

theorem lin_mul (hu : constantCoeff u = 0) (hv : constantCoeff v = 0) :
    lin (u*v) = 0 := by
  funext x
  simp [lin,part,Polynomial.coeff_mul,show Finset.antidiagonal 1 =
    ({(0,1),(1,0)} : Finset (ℕ × ℕ)) by decide, line_const,hu,hv]

theorem quad_mul (hu : constantCoeff u = 0) (hv : constantCoeff v = 0) :
    quad (u*v) = (fun x => lin u x * lin v x) := by
  funext x
  simp [quad,lin,part,Polynomial.coeff_mul,show Finset.antidiagonal 2 =
    ({(0,2),(1,1),(2,0)} : Finset (ℕ × ℕ)) by decide, line_const,hu,hv]

@[simp] theorem quad_XX (i j : Fin n) :
    quad (X i * X j) = fun x : Vec n ℚ => x i * x j := by
  rw [quad_mul (by simp) (by simp),lin_X,lin_X]

/-- A relaxation. Every nonproduct may take an arbitrary rational
linear combination of two previous values. This strengthens the lower bounds. -/
inductive Trace (n : ℕ) : ℕ → ℕ → Set (Pol n) → Prop where
  | start : Trace n 0 0 (Set.range X)
  | gate {p g : ℕ} {S : Set (Pol n)} {u v : Pol n} (a b : ℚ) :
      Trace n p g S → u ∈ S → v ∈ S → Trace n p (g+1) (insert (C a * u + C b * v) S)
  | mul {p g : ℕ} {S : Set (Pol n)} {u v : Pol n} :
      Trace n p g S → u ∈ S → v ∈ S → Trace n (p+1) g (insert (u*v) S)

variable {S : Set (Pol n)}

theorem Trace.cc (h : Trace n p g S) (hu : u ∈ S) : constantCoeff u = 0 := by
  induction h generalizing u with
  | start =>
    obtain ⟨_,rfl⟩ := hu
    simp
  | gate _ _ t hv hw ih =>
    rcases Set.mem_insert_iff.mp hu with rfl|hu
    · simp [ih hv,ih hw]
    exact ih hu
  | mul t hv hw ih =>
    rcases Set.mem_insert_iff.mp hu with rfl|hu
    · simp [ih hv]
    exact ih hu

/-- A signed output is a free selection from available wires. -/
def Out (S : Set (Pol n)) (u : Pol n) : Prop := u ∈ S ∨ -u ∈ S

def Net.symb : {m p g : ℕ} → Net n m p g → Fin m → Pol n
  | _,_,_,.start => X
  | _,_,_,.mul s i j => Fin.cons (s.symb i * s.symb j) s.symb
  | _,_,_,.gate s a i b j =>
    Fin.cons (C (a.act 1) * s.symb i + C (b.act 1) * s.symb j) s.symb

theorem Net.trace (s : Net n m p g) : Trace n p g (Set.range s.symb) := by
  have step {k : ℕ} (z : Pol n) (v : Fin k → Pol n) :
      Set.range (Fin.cons z v : Fin (k+1) → Pol n) = insert z (Set.range v) := by
    ext t
    simp [Set.mem_range]
  induction s with
  | start => exact Trace.start
  | gate s a i b j ih =>
    rw [symb, step]
    exact .gate _ _ ih ⟨i,rfl⟩ ⟨j,rfl⟩
  | mul s i j ih =>
    rw [symb, step]
    exact .mul ih ⟨i,rfl⟩ ⟨j,rfl⟩

theorem Net.symb_eval (s : Net n m p g) (x : Vec n ℚ) (i : Fin m) :
    eval x (s.symb i) = s.run x i := by
  induction s with
  | start => simp [symb,run]
  | mul s j k ih =>
    cases i using Fin.cases <;> simp [symb,run,ih]
  | gate s a j b k ih =>
    cases i using Fin.cases with
    | succ i => simpa only [symb,run,Fin.cons_succ] using ih i
    | zero =>
      have h (c : Weight) (z : ℚ) : c.act 1 * z = c.act z := by
        cases c <;> norm_num [Weight.act] <;> ring
      simp [symb,run,ih,h]

theorem Net.cast_run [CharZero F] (s : Net n m p g) (x : Vec n ℚ) (i : Fin m) :
    (s.run x i : F) = s.run (fun j => (x j : F)) i := by
  have hw (a : Weight) (x : ℚ) : ((a.act x : ℚ) : F) = a.act (x : F) := by
    cases a <;> simp [Weight.act]
  induction s with
  | start => rfl
  | mul s j k ih => cases i using Fin.cases <;> simp [run, ih]
  | gate s a j b k ih => cases i using Fin.cases <;> simp [run, ih, hw]

theorem GeneralAt.trace [CharZero F] {f : Vec n F → Vec d F}
    (h : GeneralAt f p g) (t : Fin d → Pol n)
    (spec : ∀ (x : Vec n ℚ) i, (eval x (t i) : F) = f (fun j => (x j : F)) i) :
    ∃ S, Trace n p g S ∧ ∀ i, Out S (t i) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨_,c.steps.trace,fun i => ?_⟩
  let j := (c.ports i).2
  have ht (x : Vec n ℚ) : eval x (t i) = signed (c.ports i).1 (eval x (c.steps.symb j)) := by
    apply Rat.cast_injective (α := F)
    rw [spec,← hc,Net.symb_eval]
    cases he : (c.ports i).1 <;> simp [Program.run, signed, Net.cast_run, j, he]
  by_cases he : (c.ports i).1 = true
  · right
    refine ⟨j,MvPolynomial.funext (fun x => ?_)⟩
    simp [ht, signed, he]
  left
  refine ⟨j,MvPolynomial.funext (fun x => ?_)⟩
  simp [ht, signed, he]

end QuaternionComplexity
