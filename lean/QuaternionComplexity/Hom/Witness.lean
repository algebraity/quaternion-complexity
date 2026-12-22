import QuaternionComplexity.Rot.Front
import QuaternionComplexity.Witness.RotHom9
import QuaternionComplexity.Witness.RotHom10

/-! Both homogeneous constructions also satisfy the strict condition. -/
namespace QuaternionComplexity
open Witness

variable (F : Type*) [Field F]

theorem Witness.rotHom10_strict :
    Witness.rotHom10.steps.strict (id : Vec 4 F → Vec 4 F) := by
  simp only [Witness.rotHom10,Net.strict,true_and]
  repeat' first | apply And.intro | exact coord_affine 0 | exact coord_affine 1 |
    exact coord_affine 2 | exact coord_affine 3

theorem Witness.rotHom9_strict :
    Witness.rotHom9.steps.strict (id : Vec 4 F → Vec 4 F) := by
  have a : IsAffineForm (fun x : Vec 4 F => x 0 + x 1) :=
    ⟨0,![1,1,0,0],fun x => by simp [pairing,Fin.sum_univ_succ]⟩
  have b : IsAffineForm (fun x : Vec 4 F => x 0 + -x 1) :=
    ⟨0,![1,-1,0,0],fun x => by simp [pairing,Fin.sum_univ_succ]⟩
  have c : IsAffineForm (fun x : Vec 4 F => x 2 + x 3) :=
    ⟨0,![0,0,1,1],fun x => by simp [pairing,Fin.sum_univ_succ]⟩
  have d : IsAffineForm (fun x : Vec 4 F => x 2 + -x 3) :=
    ⟨0,![0,0,1,-1],fun x => by simp [pairing,Fin.sum_univ_succ]⟩
  have e : IsAffineForm (fun x : Vec 4 F => (x 0+x 1) + (x 2+x 3)) :=
    ⟨0,![1,1,1,1],fun x => by simp [pairing,Fin.sum_univ_succ,add_assoc]⟩
  have f : IsAffineForm (fun x : Vec 4 F => (x 0+x 1) + -(x 2+x 3)) :=
    ⟨0,![1,1,-1,-1],fun x => by simp [pairing,Fin.sum_univ_succ,add_assoc]; exact add_comm _ _⟩
  simp only [Witness.rotHom9,Net.strict,true_and]
  repeat' first | apply And.intro | exact coord_affine 0 | exact coord_affine 1 |
    exact coord_affine 2 | exact coord_affine 3 | exact a | exact b | exact c | exact d | exact e | exact f

variable [CharZero F]

theorem homRotation9 : HomRotationAt F 9 15 :=
  ⟨rotHom9,rotHom9_strict F,rotHom9_correct⟩

theorem homRotation10 : HomRotationAt F 10 12 :=
  ⟨rotHom10,rotHom10_strict F,rotHom10_correct⟩

end QuaternionComplexity
