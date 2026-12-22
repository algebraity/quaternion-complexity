import QuaternionComplexity.Polynomial

/-! Strict quadratic programs with a specified list of inputs. Affineness
is a condition on the values before applying the sphere promise. Every
product must take two affine operands. The order of gates and products
and the linear combinations used elsewhere are unrestricted. -/
namespace QuaternionComplexity
variable {n m p g : ℕ} {F : Type*} [Field F]

def IsAffineForm (f : Vec 4 F → F) :=
  ∃ b : F, ∃ a : Vec 4 F, ∀ x, f x = b + pairing a x

def Net.strict (load : Vec 4 F → Vec n F) : {m p g : ℕ} → Net n m p g → Prop
  | _,_,_, .start => True
  | _,_,_, .gate s _ _ _ _ => Net.strict load s
  | _,_,_, .mul s i j =>
      Net.strict load s ∧ IsAffineForm (fun x => s.run (load x) i) ∧
        IsAffineForm (fun x => s.run (load x) j)

def UnitRotationAt (F : Type*) [Field F] (p g : ℕ) :=
  ∃ c : Program 5 9 p g, c.steps.strict (withOne (F := F)) ∧
    ∀ x : Vec 4 F, pairing x x = 1 → c.run (withOne x) = rotation x

def HomRotationAt (F : Type*) [Field F] (p g : ℕ) :=
  ∃ c : Program 4 9 p g, c.steps.strict (id : Vec 4 F → Vec 4 F) ∧
    ∀ x : Vec 4 F, c.run x = rotation x

namespace Rot
abbrev V := Vec 4 ℚ
abbrev Wire := Fn 4

theorem IsAffineForm_of_cast [CharZero F] {f : Wire} {u : Vec 4 F → F}
    (h : IsAffineForm u) (eq : ∀ x : V, (f x : F) = u (fun j => x j)) :
    IsAffineForm f := by
  obtain ⟨b,a,ha⟩ := h
  have c : (f 0 : F) = b := by simp [eq,ha,pairing]
  have e (i : Fin 4) : ((f (axis i) - f 0 : ℚ) : F) = a i := by
    rw [Rat.cast_sub,c,eq,ha,show (fun j => ((axis i j : ℚ) : F)) = axis i by
      funext j;simp [axis,apply_ite Rat.cast],pairing_axis]
    ring
  refine ⟨f 0,fun i => f (axis i) - f 0,fun x => ?_⟩
  apply Rat.cast_injective (α := F)
  simp [eq x,ha,pairing,c,e]

variable {load : V → Vec n ℚ} {lift : Vec 4 F → Vec n F}

theorem strict_descend [CharZero F] (h : ∀ (x : V) i, ((load x i : ℚ) : F) = lift (fun j => x j) i)
    (s : Net n m p g) (hs : s.strict lift) : s.strict load := by
  induction s with
  | start => trivial
  | gate _ _ _ _ _ ih => exact ih hs
  | mul s i j ih =>
    obtain ⟨st,hi,hj⟩ := hs
    have e (k) (x : V) : (s.run (load x) k : F) = s.run (lift (fun j => x j)) k := by
      rw [Net.cast_run,funext (h x)]
    exact ⟨ih st,IsAffineForm_of_cast hi (e _),IsAffineForm_of_cast hj (e _)⟩

theorem output_descend [CharZero F] (h : ∀ (x : V) i, ((load x i : ℚ) : F) = lift (fun j => x j) i)
    (c : Program n 9 p g) (x : V) (he : c.run (lift (fun j => x j)) = rotation (F := F) (fun j => x j)) :
    c.run (load x) = rotation x := by
  funext k
  apply Rat.cast_injective (α := F)
  have e : ((c.run (load x) k : ℚ) : F) = c.run (lift (fun j => x j)) k := by
    simp only [Program.run,signed,apply_ite Rat.cast,Rat.cast_neg,Net.cast_run,funext (h x)]
  rw [e,he]
  fin_cases k <;> simp [rotation,pow_two]

theorem cast_input [CharZero F] (x : V) (i : Fin 5) :
    ((withOne x i : ℚ) : F) = withOne (F := F) (fun j => x j) i := by
  fin_cases i <;> simp [withOne]

theorem cast_unit [CharZero F] (x : V) (hx : pairing x x = 1) :
    pairing (F := F) (fun i => x i) (fun i => x i) = 1 := by
  simpa [pairing] using congrArg (Rat.cast (K := F)) hx

end Rot
end QuaternionComplexity
