import QuaternionComplexity.Rot.Lower
import QuaternionComplexity.Front
import QuaternionComplexity.High.Optimal
import QuaternionComplexity.Witness.RotUnit9
import QuaternionComplexity.Witness.RotUnit10

namespace QuaternionComplexity

theorem coord_affine {F : Type*} [Field F] (i : Fin 4) :
    IsAffineForm (fun x : Vec 4 F => x i) := ⟨0,axis i,by simp⟩

theorem Witness.rotUnit9_strict (F : Type*) [Field F] :
    Witness.rotUnit9.steps.strict (withOne (F := F)) := by
  simp only [Witness.rotUnit9,Net.strict,true_and]
  repeat' first | apply And.intro | exact coord_affine 0 | exact coord_affine 1 |
    exact coord_affine 2 | exact coord_affine 3

theorem Witness.rotUnit10_strict (F : Type*) [Field F] :
    Witness.rotUnit10.steps.strict (withOne (F := F)) := by
  simp only [Witness.rotUnit10,Net.strict,true_and]
  repeat' first | apply And.intro | exact coord_affine 0 | exact coord_affine 1 |
    exact coord_affine 2 | exact coord_affine 3

theorem unitRotation9 (F : Type*) [Field F] [CharZero F] : UnitRotationAt F 9 11 :=
  ⟨Witness.rotUnit9,Witness.rotUnit9_strict F,Witness.rotUnit9_correct⟩

theorem unitRotation10 (F : Type*) [Field F] [CharZero F] : UnitRotationAt F 10 10 :=
  ⟨Witness.rotUnit10,Witness.rotUnit10_strict F,Witness.rotUnit10_correct⟩

theorem unitRotation_front (F : Type*) [Field F] [CharZero F] :
    IsFront (UnitRotationAt F) [(9,11),(10,10)] :=
  front_pair (unitRotation9 F) (unitRotation10 F)
    (by decide) (by decide) (fun _ _ => unitRotation_bounds)

theorem unitRotation_20 (F : Type*) [Field F] [CharZero F] :
    OptimalTotal (UnitRotationAt F) 20 :=
  ⟨by intro p g h;have := unitRotation_bounds h;omega,9,11,unitRotation9 F,rfl⟩

end QuaternionComplexity
