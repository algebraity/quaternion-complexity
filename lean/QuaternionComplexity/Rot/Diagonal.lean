import QuaternionComplexity.Rot.Squares
import QuaternionComplexity.Rot.Spare
import QuaternionComplexity.Rot.Flip

/-! Diagonal values of each possible type of wire. An affine spare can
only supply one additional direction, its square, which is nonnegative
at all four axes. If the spare is not affine then only coordinate squares
can contribute nonconstant product directions. -/
noncomputable section
namespace QuaternionComplexity.Rot
open Finset
open scoped Classical

def diag (f : Wire) : V := fun i => evenAt f (axis i)

def Plain (A : Fin 4 → Prop) (x : V) := Line (χ 0) x ∨ ∃ i, A i ∧ Line (axis i) x

def Allowed (P : Finset Wire) (w : Wire) (i : Fin 4) := Has P i ∨ IsAffineForm w

def extra (w : Wire) : V := if IsAffineForm w then diag (w*w) else diag w

variable {A : Fin 4 → Prop} {x : V} {f g w : Wire} {S : Set Wire} {G P : Finset Wire} {i : Fin 4}

theorem Plain.scale (h : Plain A x) (a : ℚ) : Plain A (a • x) := by
  rcases h with h|⟨l,hl,h⟩
  · exact .inl (h.scale a)
  exact .inr ⟨_,hl,h.scale a⟩

theorem Plain.old (h : Plain A x) (hi : i ≠ 0) : Old A i x :=
  h.imp_left (fun hl => ⟨0,hi.symm,hl⟩)

theorem Plain.zero (A) : Plain A 0 := .inl ⟨0,(zero_smul ..).symm⟩

theorem diag_add (a b : ℚ) (f g : Wire) :
    diag (a • f + b • g) = a • diag f + b • diag g := by
  funext i
  simp only [diag,evenAt,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem diag_scale (a : ℚ) (f : Wire) : diag (a • f) = a • diag f := by
  simpa only [zero_smul,add_zero] using diag_add a 0 f f

theorem diag_affine (h : IsAffineForm f) : Plain A (diag f) := by
  obtain ⟨a,u,hu⟩ := h
  exact .inl ⟨a,by funext i; simp [diag,even_affine hu,χ_zero]⟩

theorem square_nonneg (w : Wire) (i : Fin 4) : 0 ≤ diag (w*w) i :=
  div_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (by decide)

theorem diag_source (h : source f) : Plain A (diag f) := diag_affine h.affine

theorem diag_coord (c : ℚ) (i : Fin 4) (f : Wire) :
    Line (axis i) (diag ((fun x => c * x i : Wire) * f)) := by
  refine ⟨diag ((fun x => c * x i : Wire) * f) i,?_⟩
  funext j
  by_cases e : i = j
  · subst j;simp [axis]
  simp [diag,axis,e,Ne.symm e,evenAt]

theorem diag_const (a : ℚ) (h : IsAffineForm f) :
    Plain A (diag ((fun _ => a : Wire) * f)) := by
  change Plain A (diag (a • f))
  rw [diag_scale]
  exact (diag_affine h).scale _

theorem diag_coord_pair {a b : ℚ} {i j}
    (hp : ((fun x => a * x i : Wire) * fun x => b * x j) ∈ P) :
    Plain (Allowed P w) (diag ((fun x => a * x i : Wire) * fun x => b * x j)) := by
  by_cases he : i = j
  · subst j
    have eq : ((fun x => a * x i : Wire) * fun x => b * x i) = (a*b) • sq i := by
      funext x
      simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,sq]
      ring
    by_cases z : a*b = 0
    · rw [eq,z,zero_smul]
      exact diag_affine ⟨0,0,by simp⟩
    exact .inr ⟨i,.inl ⟨_,hp,a*b,z,eq⟩,diag_coord _ _ _⟩
  have h : diag ((fun x => a * x i : Wire) * fun x => b * x j) = 0 := by
    funext k
    by_cases e : k = i
    · simp [diag,evenAt,axis,e,he]
    simp [diag,evenAt,axis,e]
  rw [h]
  exact Plain.zero _

theorem diag_product (h : History S G P) (a : Assigned G w)
    (hf : f ∈ S) (hg : g ∈ S) (af : IsAffineForm f) (ag : IsAffineForm g) (hp : f*g ∈ P) :
    Plain (Allowed P w) (diag (f*g)) ∨ (IsAffineForm w ∧ Line (extra w) (diag (f*g))) := by
  have u := origin h a hf af
  have v := origin h a hg ag
  rcases u with ⟨c,rfl⟩|⟨i,c,rfl⟩|⟨hw,c,rfl⟩
  · exact .inl (diag_const _ ag)
  · rcases v with ⟨b,rfl⟩|⟨j,b,rfl⟩|⟨hw,b,rfl⟩
    · rw [mul_comm];exact .inl (diag_const _ af)
    · exact .inl (diag_coord_pair hp)
    exact .inl (.inr ⟨_,.inr hw,diag_coord _ _ _⟩)
  rcases v with ⟨b,rfl⟩|⟨j,b,rfl⟩|⟨_,b,rfl⟩
  · rw [mul_comm];exact .inl (diag_const _ af)
  · rw [mul_comm];exact .inl (.inr ⟨_,.inr hw,diag_coord _ _ _⟩)
  have e : (c • w)*(b • w) = (c*b) • (w*w) := by
    funext x
    simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    ring
  exact .inr ⟨hw,c*b,by rw [e,diag_scale,extra,ite_eq_left hw]⟩

end QuaternionComplexity.Rot
