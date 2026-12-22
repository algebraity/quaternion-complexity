import QuaternionComplexity.Rot.Planes
import QuaternionComplexity.Imag.Paths44

/-! Projection to linear and quadratic parts of an arbitrary
constant-free program. A product always contributes the product of
the linear parts, even when its inputs have higher degree. -/
noncomputable section
namespace QuaternionComplexity.Hom
open MvPolynomial Rot Finset
open scoped Classical

abbrev Signal := V × Wire

def input (i : Fin 4) : Signal := (axis i, 0)
def goal (i : Fin 9) : Signal := (0,fun x => rotation x i)
def times (u v : Signal) : Signal := (0,fun x => pairing u.1 x * pairing v.1 x)

def Shows (u : Signal) (i : Fin 9) := u = goal i ∨ u = -goal i
def Outputs (S : Set Signal) := ∀ i, ∃ u ∈ S, Shows u i

inductive Run : Set Signal → Finset Signal → Finset Signal → Prop where
  | start : Run (Set.range input) ∅ ∅
  | gate {S G P u v} {a b : ℚ} : Run S G P → u ∈ S → v ∈ S → Scale a → Scale b →
      Run (insert (a • u + b • v) S) (insert (a • u + b • v) G) P
  | mul {S G P u v} : Run S G P → u ∈ S → v ∈ S →
      Run (insert (times u v) S) G (insert (times u v) P)

variable {m p g : ℕ} {S : Set Signal} {G P : Finset Signal} {u v : Signal}
    {F : Type*} [Field F] [CharZero F]

def project (w : Pol 4) : Signal := (fun i => lin w (axis i), quad w)

theorem project_mul {x y : Pol 4} (cx : constantCoeff x = 0) (cy : constantCoeff y = 0) :
    project (x*y) = times (project x) (project y) := by
  have rep (w : Pol 4) (z : V) : pairing (project w).1 z = lin w z := by
    have h : ∑ i, z i • (axis i : V) = z := by
      funext i
      simp [Finset.sum_apply,axis,mul_ite]
    have e := congrArg (first w) h
    simpa [pairing,project,map_sum,mul_comm] using e
  ext z
  · simp [project,times,lin_mul cx cy]
  change quad (x*y) z = pairing (project x).1 z * pairing (project y).1 z
  rw [rep,rep,quad_mul cx cy]

theorem project_gate (x y : Pol 4) (a b : ℚ) :
    project (C a * x + C b * y) = a • project x + b • project y := by
  ext <;> simp [project]

def states (s : Net 4 m p g) := Set.range (fun i => project (s.symb i))

theorem run (s : Net 4 m p g) : ∃ G P, Run (states s) G P ∧ G.card ≤ g ∧ P.card ≤ p := by
  have cons {k} (x : Pol 4) (t : Fin k → Pol 4) :
      Set.range (fun i => project ((Fin.cons x t : Fin (k+1) → Pol 4) i)) =
        insert (project x) (Set.range (fun i => project (t i))) := by
    ext w
    constructor
    · rintro ⟨i,rfl⟩
      cases i using Fin.cases with
      | zero => exact Set.mem_insert _ _
      | succ i => exact Set.mem_insert_of_mem _ ⟨i,rfl⟩
    intro hw
    rcases Set.mem_insert_iff.mp hw with rfl|⟨i,rfl⟩
    · exact ⟨0,rfl⟩
    exact ⟨i.succ,rfl⟩
  induction s with
  | start =>
    have e : states (.start (n := 4)) = Set.range input := by
      unfold states
      congr 1
      funext i
      ext <;> simp [Net.symb,project,input,axis,eq_comm]
    rw [e]
    exact ⟨_,_,.start,by simp,by simp⟩
  | gate s a i b j ih =>
    obtain ⟨G,P,h,hg,hp⟩ := ih
    rw [states,Net.symb,cons,project_gate]
    exact ⟨_,_,h.gate ⟨i,rfl⟩ ⟨j,rfl⟩ (.weight a) (.weight b),
      (card_insert_le ..).trans (by omega),hp⟩
  | mul s i j ih =>
    obtain ⟨G,P,h,hg,hp⟩ := ih
    rw [states,Net.symb,cons,project_mul (s.trace.cc ⟨i,rfl⟩) (s.trace.cc ⟨j,rfl⟩)]
    exact ⟨_,_,h.mul ⟨i,rfl⟩ ⟨j,rfl⟩,hg,(card_insert_le ..).trans (by omega)⟩

def targetPoly (i : Fin 9) : Pol 4 := rotation (F := Pol 4) X i

theorem targetPoly_eval (x : V) (i : Fin 9) : eval x (targetPoly i) = rotation x i := by
  fin_cases i <;> simp [targetPoly,rotation]

theorem targetPoly_project (i : Fin 9) : project (targetPoly i) = goal i := by
  have f (x : V) : line x (targetPoly i) = Polynomial.C (rotation x i) * Polynomial.X^2 := by
    have e (j : Fin 4) : line x (X j) = Polynomial.C (x j) * Polynomial.X := eval₂Hom_X' _ _ _
    have two : Polynomial.C (2 : ℚ) = 2 := map_ofNat _ _
    fin_cases i <;> simp [e,two,show line x 2 = 2 from map_ofNat _ _,targetPoly,rotation] <;> ring
  ext x <;> simp [project,goal,lin,quad,part,f]

theorem extract (a : GeneralAt (rotation (F := F)) p g) :
    ∃ S G P, Run S G P ∧ G.card ≤ g ∧ P.card ≤ p ∧ Outputs S := by
  obtain ⟨c,hc⟩ := a
  obtain ⟨G,P,h,hg,hp⟩ := run c.steps
  refine ⟨_,_,_,h,hg,hp,fun i => ⟨_,⟨(c.ports i).2,rfl⟩,?_⟩⟩
  let t := c.steps.symb (c.ports i).2
  have e (x : V) : eval x (targetPoly i) = signed (c.ports i).1 (eval x t) := by
    apply Rat.cast_injective (α := F)
    rw [targetPoly_eval,show ((rotation x i : ℚ) : F) = rotation (F := F) (fun j => x j) i by
      fin_cases i <;> simp [rotation,pow_two],← hc]
    unfold t
    cases he : (c.ports i).1 <;> simp [Program.run,signed,Net.symb_eval,Net.cast_run,he]
  change Shows (project t) i
  cases he : (c.ports i).1
  · left
    have ht : t = targetPoly i := MvPolynomial.funext (fun x => by simp [e,he,signed])
    rw [ht,targetPoly_project]
  right
  have ht : t = -targetPoly i := MvPolynomial.funext (fun x => by simp [e,he,signed])
  rw [ht,← targetPoly_project]
  ext <;> simp [project]

end QuaternionComplexity.Hom
