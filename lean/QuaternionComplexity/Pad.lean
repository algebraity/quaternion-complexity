import QuaternionComplexity.Rot.Front
import QuaternionComplexity.Pareto

/-! Turn a simultaneous budget into exact counts by inserting
unused instructions. For strict quadratic programs the extra
products use a known input wire. -/
namespace QuaternionComplexity

def Upward (A : ℕ → ℕ → Prop) : Prop :=
  ∀ {p g m k}, A p g → p ≤ m → g ≤ k → A m k

theorem IsFront.iff_exact {A : ℕ → ℕ → Prop} {P}
    (h : IsFront A P) (inc : Upward A) (p g : ℕ) :
    A p g ↔ ∃ x ∈ P, x.1 ≤ p ∧ x.2 ≤ g := by
  rw [← h.iff_budget]
  constructor
  · exact fun a => ⟨_,_,a,le_rfl,le_rfl⟩
  rintro ⟨_,_,a,hp,hg⟩
  exact inc a hp hg

variable {n d w p g m k : ℕ} {F : Type*} [Field F]

def Net.inputWire (i : Fin n) : {w p g : ℕ} → Net n w p g → Fin w
  | _,_,_,.start => i
  | _,_,_,.gate s _ _ _ _ => (s.inputWire i).succ
  | _,_,_,.mul s _ _ => (s.inputWire i).succ

theorem Net.inputWire_eval (i : Fin n) (s : Net n w p g) (x : Vec n F) :
    s.run x (s.inputWire i) = x i := by
  induction s with
  | start => rfl
  | gate _ _ _ _ _ ih | mul _ _ _ ih => simpa only [run,inputWire,Fin.cons_succ] using ih

namespace Program
variable (c : Program n d p g) (i : Fin n)

def assemble (s : Net n w p g) (port : Fin d → Bool × Fin w) (h : w = n+p+g) :
    Program n d p g := by
  subst w
  exact ⟨s,port⟩

theorem assemble_run (s : Net n w p g) (port : Fin d → Bool × Fin w) (h : w = n+p+g)
    (x : Vec n F) (j : Fin d) :
    (assemble s port h).run x j = signed (port j).1 (s.run x (port j).2) := by
  subst w
  rfl

theorem assemble_strict (s : Net n w p g) (port : Fin d → Bool × Fin w) (h : w = n+p+g)
    (load : Vec 4 F → Vec n F) : (assemble s port h).steps.strict load ↔ s.strict load := by
  subst w
  rfl

def unusedProduct : Program n d (p+1) g :=
  assemble (c.steps.mul (c.steps.inputWire i) (c.steps.inputWire i))
    (fun j => ((c.ports j).1,(c.ports j).2.succ)) (by omega)

def unusedGate : Program n d p (g+1) where
  steps := c.steps.gate .pos (c.steps.inputWire i) .pos (c.steps.inputWire i)
  ports j := ((c.ports j).1,(c.ports j).2.succ)

theorem unusedProduct_run (x : Vec n F) : (c.unusedProduct i).run x = c.run x := by
  funext j
  rw [unusedProduct,assemble_run]
  rfl

theorem unusedGate_run (x : Vec n F) : (c.unusedGate i).run x = c.run x := by
  funext j
  simp only [run,unusedGate,Net.run,Fin.cons_succ]

def Extends (F : Type*) [Field F] (c : Program n d p g) (t : Program n d m k) : Prop :=
  (∀ x : Vec n F, t.run x = c.run x) ∧
  (∀ load : Vec 4 F → Vec n F, (∀ j, IsAffineForm (fun x => load x j)) →
    c.steps.strict load → t.steps.strict load)

theorem pad (F : Type*) [Field F] (i : Fin n) (hp : p ≤ m) (hg : g ≤ k) :
    ∃ t : Program n d m k, Extends F c t := by
  have e : ∃ t : Program n d p k, Extends F c t := by
    induction k, hg using Nat.le_induction with
    | base => exact ⟨c,fun _ => rfl,fun _ _ => id⟩
    | succ k _ ih =>
      obtain ⟨t,h,s⟩ := ih
      exact ⟨t.unusedGate i,fun x => (t.unusedGate_run i x).trans (h x),s⟩
  induction m, hp using Nat.le_induction with
  | base => exact e
  | succ m _ ih =>
    obtain ⟨t,h,s⟩ := ih
    refine ⟨t.unusedProduct i,fun x => (t.unusedProduct_run i x).trans (h x),?_⟩
    intro load a hc
    have aff : IsAffineForm (fun x => t.steps.run (load x) (t.steps.inputWire i)) := by
      simp only [Net.inputWire_eval]
      exact a i
    rw [unusedProduct,assemble_strict]
    exact ⟨s _ a hc,aff,aff⟩

end Program

theorem general_upward (f : Vec n F → Vec d F) (hn : 0 < n) : Upward (GeneralAt f) := by
  rintro p g m k ⟨c,h⟩ hp hg
  obtain ⟨t,e,_⟩ := c.pad F ⟨0,hn⟩ hp hg
  exact ⟨t,fun x => (e x).trans (h x)⟩

theorem unitRotation_upward (F : Type*) [Field F] : Upward (UnitRotationAt F) := by
  rintro p g m k ⟨c,h,v⟩ hp hg
  obtain ⟨t,e,s⟩ := c.pad F 0 hp hg
  refine ⟨t,s _ ?_ h,fun x hx => (e _).trans (v x hx)⟩
  intro j
  fin_cases j
  · exact coord_affine 0
  · exact coord_affine 1
  · exact coord_affine 2
  · exact coord_affine 3
  exact ⟨1,0,by simp [withOne]⟩

theorem homRotation_upward (F : Type*) [Field F] : Upward (HomRotationAt F) := by
  rintro p g m k ⟨c,h,v⟩ hp hg
  obtain ⟨t,e,s⟩ := c.pad F 0 hp hg
  exact ⟨t,s _ coord_affine h,fun x => (e _).trans (v x)⟩

theorem IsFront.bilinear_upward {a b : ℕ} {f : Vec a F → Vec b F → Vec d F} {P}
    (h : IsFront (BilinearAt f) P) (pos : ∀ x ∈ P, 0 < x.1) : Upward (BilinearAt f) := by
  intro p g m k a hp hg
  obtain ⟨x,hx,he,_⟩ := h.covers p g a
  exact a.raise_counts ((pos x hx).trans_le he) hp hg

end QuaternionComplexity
