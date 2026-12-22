import QuaternionComplexity.Hom.Rank
import QuaternionComplexity.Hom.Lines

/-! Keep all four linear coefficients and all ten quadratic
coefficients modulo three. The diagonal quadratic entries come first. -/
noncomputable section
namespace QuaternionComplexity.Hom
open Imag Rot Finset

abbrev Q := Vec 10 K

def mixed {R : Type} [CommRing R] (x y : Vec 4 R) (i j : Fin 4) := x i * y j + x j * y i

def outer {R : Type} [CommRing R] (x y : Vec 4 R) : Vec 10 R :=
  ![x 0*y 0,x 1*y 1,x 2*y 2,x 3*y 3,mixed x y 0 1,mixed x y 0 2,mixed x y 0 3,
    mixed x y 1 2,mixed x y 1 3,mixed x y 2 3]

def coeff (u : Signal) : Vec 10 ℚ :=
  let d (i) := u.2 (axis i)
  let w (i j) := u.2 (axis i + axis j) - d i - d j
  ![d 0,d 1,d 2,d 3,w 0 1,w 0 2,w 0 3,w 1 2,w 1 3,w 2 3]

def diag (q : Q) : W := ![q 0,q 1,q 2,q 3]
def plain {R : Type} [CommRing R] (x y : Vec 4 R) := fun i => x i * y i

theorem coeff_times (u v : Signal) : coeff (times u v) = outer u.1 v.1 := by
  funext i
  fin_cases i <;> simp [coeff,outer,mixed,times,pairing_add_right] <;> ring

theorem coeff_mix (a b : ℚ) (u v : Signal) : coeff (a • u + b • v) = a • coeff u + b • coeff v := by
  funext i
  fin_cases i <;> simp [coeff] <;> ring

theorem coeff_neg (u : Signal) : coeff (-u) = -coeff u := by
  funext i
  fin_cases i <;> simp [coeff] <;> ring

/- A default value on non-dyadic arguments is immaterial. All uses
on projected wires have a proof that the reduction exists. -/
open scoped Classical in
def red (x : ℚ) : K := if h : ∃ a, Mod3 x a then Classical.choose h else 0

def L (u : Signal) : W := fun i => red (u.1 i)
def quadK (u : Signal) : Q := fun i => red (coeff u i)
def D (u : Signal) : W := diag (quadK u)

theorem red_eq {x : ℚ} {a : K} (h : Mod3 x a) : red x = a := by
  have e : ∃ z, Mod3 x z := ⟨_,h⟩
  simp only [red,e,↓reduceDIte]
  exact (Classical.choose_spec e).unique h

@[simp] theorem red_zero : red 0 = 0 := red_eq Mod3.zero

variable {S : Set Signal} {G P : Finset Signal} {u v : Signal} {j : Fin 9}
    {a b : ℚ} {c d : K}

theorem outer_reduce {x y : W} (hx : Reduce u.1 x) (hy : Reduce v.1 y) :
    Reduce (coeff (times u v)) (outer x y) := by
  rw [coeff_times]
  intro i
  fin_cases i <;> simp [outer,mixed] <;>
    first | exact (hx _).mul (hy _) | exact ((hx _).mul (hy _)).add ((hx _).mul (hy _))

def Reduces (u : Signal) := Reduce u.1 (L u) ∧ Reduce (coeff u) (quadK u)

theorem reduce_of {x : W} {q : Q} (hx : Reduce u.1 x) (hq : Reduce (coeff u) q) :
    Reduces u := by
  constructor
  · rwa [show L u = x from funext fun i => red_eq (hx i)]
  rwa [show quadK u = q from funext fun i => red_eq (hq i)]

theorem Run.reds (h : Run S G P) (hu : u ∈ S) : Reduces u := by
  induction h generalizing u with
  | start =>
    obtain ⟨i,rfl⟩ := hu
    refine reduce_of (x := axis i) (q := 0) (Reduce.axis i) ?_
    intro k
    fin_cases k <;> simpa [coeff,input] using Mod3.zero
  | gate _ hv hw ha hb ih =>
    rcases Set.mem_insert_iff.mp hu with rfl|hu
    · obtain ⟨_,_,a⟩ := Mod3.scale ha
      obtain ⟨_,_,b⟩ := Mod3.scale hb
      have y := (Reduce.scale a (ih hv).2).add (Reduce.scale b (ih hw).2)
      rw [← coeff_mix] at y
      exact reduce_of ((Reduce.scale a (ih hv).1).add (Reduce.scale b (ih hw).1)) y
    exact ih hu
  | mul _ hv hw ih =>
    rcases Set.mem_insert_iff.mp hu with rfl|hu
    · exact reduce_of (x := 0) (fun _ => Mod3.zero) (outer_reduce (ih hv).1 (ih hw).1)
    exact ih hu

theorem red_mix (hu : Reduces u) (hv : Reduces v) (ha : Mod3 a c) (hb : Mod3 b d) :
    L (a • u + b • v) = c • L u + d • L v ∧
    quadK (a • u + b • v) = c • quadK u + d • quadK v := by
  refine ⟨funext fun i => red_eq ((ha.mul (hu.1 i)).add (hb.mul (hv.1 i))),?_⟩
  funext i
  rw [quadK,coeff_mix]
  exact red_eq ((ha.mul (hu.2 i)).add (hb.mul (hv.2 i)))

theorem D_mix (hu : Reduces u) (hv : Reduces v) (ha : Mod3 a c) (hb : Mod3 b d) :
    D (a • u + b • v) = c • D u + d • D v := by
  simp only [D,(red_mix hu hv ha hb).2]
  funext i
  fin_cases i <;> rfl

theorem outer_eq (hu : Reduces u) (hv : Reduces v) :
    quadK (times u v) = outer (L u) (L v) :=
  funext fun i => red_eq (outer_reduce hu.1 hv.1 i)

theorem D_mul (hu : Reduces u) (hv : Reduces v) : D (times u v) = plain (L u) (L v) := by
  rw [D,outer_eq hu hv]
  funext i
  fin_cases i <;> rfl

theorem L_zero (h : u.1 = 0) : L u = 0 := by funext i;simp [L,h]

theorem input_eq (i : Fin 4) : L (input i) = axis i ∧ D (input i) = 0 := by
  have h := Run.start.reds (u := input i) ⟨_,rfl⟩
  refine ⟨h.1.unique (Reduce.axis i),?_⟩
  funext k
  fin_cases k <;> simp [D,diag,quadK,coeff,input]

theorem trace_zero (hu : Reduces u) (hv : Reduces v) (ht : tr (times u v) = 0) :
    pairing (L u) (L v) = 0 := by
  rw [tr_times] at ht
  have e : Mod3 (pairing u.1 v.1) (pairing (L u) (L v)) :=
    Mod3.sum univ (fun i => (hu.1 i).mul (hv.1 i))
  exact (ht ▸ e : Mod3 0 (pairing (L u) (L v))).unique Mod3.zero

end QuaternionComplexity.Hom
