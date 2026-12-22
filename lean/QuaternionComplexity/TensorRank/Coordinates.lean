import QuaternionComplexity.TensorRank.Basic
import QuaternionComplexity.TensorRank.Diagonal
import QuaternionComplexity.TensorRank.Five
import QuaternionComplexity.Dot
import QuaternionComplexity.Cross.Front
import QuaternionComplexity.Witness.Imag6

/-! Exact tensor ranks of the bilinear coordinate maps over arbitrary fields. -/
namespace QuaternionComplexity

variable (F : Type*) [Field F]

/-- The one-output dot product has rank equal to the dimension, including zero. -/
theorem dot_tensorRank (m : ℕ) : HasTensorRank F (dot (F := F) (n := m)) m := by
  refine HasTensorRank.of_formula ⟨axis, axis, fun _ _ => 1, ?_⟩ Formula.dot_lower
  intro x y k
  simp [dot, pairing, axis, ite_mul]

/-- The same dot product with scalar output. -/
theorem pairing_tensorRank (m : ℕ) : HasTensorRank F (pairing (n := m) (F := F)) m :=
  (dot_tensorRank F m).of_equiv (.refl F _) (.refl F _) (LinearEquiv.funUnique (Fin 1) F F).symm
    fun _ _ => rfl

/-- The three-dimensional cross product has rank five over any field. -/
theorem cross_tensorRank : HasTensorRank F (cross (F := F)) 5 :=
  .of_formula (Witness.cross5.formula Witness.cross5_correct) Cross.rank

/-- The three imaginary coordinates of the commutator have rank five when two is invertible. -/
theorem commutator_tensorRank [NeZero (2 : F)] : HasTensorRank F (commutator (F := F)) 5 :=
  .of_formula (Witness.comm5.formula Witness.comm5_correct)
    fun d => Cross.rank (Cross.ofComm d)

/-- In characteristic two the commutator is identically zero. -/
theorem commutator_tensorRank_of_two_eq_zero (h : (2 : F) = 0) :
    HasTensorRank F (commutator (F := F)) 0 := by
  refine ⟨⟨0, 0, 0, fun x y => ?_⟩, fun _ _ => Nat.zero_le _⟩
  simp [commutator, commutator_eq, h]
  funext i
  fin_cases i <;> rfl

theorem commutator_tensorRank_charTwo [CharP F 2] : HasTensorRank F (commutator (F := F)) 0 :=
  commutator_tensorRank_of_two_eq_zero F (by simpa using CharP.cast_eq_zero F 2)

/-- The scalar and the three cross coordinates together have rank six
whenever the ternary sum of squares is anisotropic. -/
theorem imagProduct_tensorRank_of_anisotropic
    (h : ∀ x : Vec 3 F, pairing x x = 0 → x = 0) :
    HasTensorRank F (imagProduct (F := F)) 6 :=
  .of_formula (Witness.imag6.formula Witness.imag6_correct)
    fun d => d.imagProduct_lower_of_anisotropic h

theorem imagProduct_tensorRank [LinearOrder F] [IsStrictOrderedRing F] :
    HasTensorRank F (imagProduct (F := F)) 6 :=
  imagProduct_tensorRank_of_anisotropic F fun _ => Ordered.pairing_self_eq_zero

/-- In characteristic two the pure product still takes six products. -/
theorem imagProduct_tensorRank_of_two_eq_zero (h : (2 : F) = 0) :
    HasTensorRank F (imagProduct (F := F)) 6 :=
  .of_formula (Witness.imag6.formula Witness.imag6_correct)
    fun d => d.imagProduct_lower_of_two_eq_zero h

/-- Over a field of characteristic different from two in which `-1` is a
sum of two squares, all four outputs together cost only five products. -/
theorem imagProduct_tensorRank_of_sum_sq [NeZero (2 : F)] (h : ∃ u v : F, u ^ 2 + v ^ 2 = -1) :
    HasTensorRank F (imagProduct (F := F)) 5 := by
  obtain ⟨u, v, h⟩ := h
  exact .of_formula (Witness.imag5 u v h) Formula.imagProduct_five_le

open scoped Classical in
/-- The pure product is classified over every field by the characteristic
and the solvability of `u² + v² = -1`. -/
theorem imagProduct_tensorRank_field :
    HasTensorRank F (imagProduct (F := F))
      (if (2 : F) ≠ 0 ∧ ∃ u v : F, u ^ 2 + v ^ 2 = -1 then 5 else 6) := by
  split
  next h =>
    let : NeZero (2 : F) := ⟨h.1⟩
    exact imagProduct_tensorRank_of_sum_sq F h.2
  next h =>
    by_cases h₂ : (2 : F) = 0
    · exact imagProduct_tensorRank_of_two_eq_zero F h₂
    exact imagProduct_tensorRank_of_anisotropic F
      (pairing_anisotropic_of_not_sum_sq fun hs => h ⟨h₂, hs⟩)

end QuaternionComplexity
