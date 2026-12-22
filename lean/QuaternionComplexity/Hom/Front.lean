import QuaternionComplexity.Hom.Floor
import QuaternionComplexity.Hom.Exclude
import QuaternionComplexity.Hom.Witness
import QuaternionComplexity.Totals

/-! Exact Pareto fronts for the homogeneous rotation matrix.
The lower bounds allow arbitrary products of earlier wires.
Both witnessing programs use only products of linear forms. -/
namespace QuaternionComplexity

variable {F : Type*} [Field F] [CharZero F] {p g : ℕ}

theorem rotation_bounds (a : GeneralAt (rotation (F := F)) p g) :
    (9 ≤ p ∧ 15 ≤ g) ∨ (10 ≤ p ∧ 12 ≤ g) := by
  obtain ⟨_,_,_,h,hg,hp,o⟩ := Hom.extract a
  have := Hom.products h o
  have := Hom.twelve h o
  have := Hom.fifteen h o
  omega

omit [CharZero F] in
theorem HomRotationAt.feasible (a : HomRotationAt F p g) :
    GeneralAt (rotation (F := F)) p g := by
  obtain ⟨c,_,e⟩ := a
  exact ⟨_,e⟩

variable (F : Type*) [Field F] [CharZero F]

theorem rotation_front : IsFront (GeneralAt (rotation (F := F))) [(9,15),(10,12)] :=
  front_pair (Witness.rotHom9_attains F) (Witness.rotHom10_attains F)
    (by decide) (by decide) (fun _ _ => rotation_bounds)

theorem homRotation_front : IsFront (HomRotationAt F) [(9,15),(10,12)] :=
  front_pair (homRotation9 F) (homRotation10 F)
    (by decide) (by decide) (fun _ _ h => rotation_bounds h.feasible)

theorem rotation_22 : OptimalTotal (GeneralAt (rotation (F := F))) 22 :=
  (rotation_front F).optimalTotal (by simp) (by simp)

theorem homRotation_22 : OptimalTotal (HomRotationAt F) 22 :=
  (homRotation_front F).optimalTotal (by simp) (by simp)

theorem rotation_9 : IsGateMin (GeneralAt (rotation (F := F))) 9 15 :=
  ⟨Witness.rotHom9_attains F,fun _ h => by have := rotation_bounds h;omega⟩

theorem homRotation_9 : IsGateMin (HomRotationAt F) 9 15 :=
  ⟨homRotation9 F,fun _ h => (rotation_9 F).least _ h.feasible⟩

end QuaternionComplexity
