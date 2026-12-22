import QuaternionComplexity.Rot.Diagonal

/-! Apply the first-occurrence argument in the actual order of the
program. Neither products nor the other outputs can substitute for
the additional direction in a diagonal gate. -/
noncomputable section
namespace QuaternionComplexity.Rot
open Finset

def visible : Fin 9 → V := ![χ 1,0,0,0,χ 2,0,0,0,χ 3]
def port : Fin 4 → Fin 9 := ![0,0,4,8]

theorem visible_port : ∀ i, i ≠ 0 → visible (port i) = χ i := by decide +kernel
theorem visible_value : ∀ j k, (rotation (axis k) j : ℚ) = visible j k := by decide +kernel
theorem visible_cases : ∀ j, visible j = 0 ∨ ∃ i, i ≠ 0 ∧ visible j = χ i := by decide +kernel

variable {S : Set Wire} {G P : Finset Wire} {w f : Wire} {i : Fin 4}

theorem Target.projection {j : Fin 9} (t : Target f j) : Present (visible j) (diag f) := by
  obtain ⟨a,ha,h⟩ := t
  refine ⟨a,ha,?_⟩
  funext k
  rw [diag,Target.even h _ (by simp [sphere,axis]),visible_value,Pi.smul_apply,smul_eq_mul]

theorem Outputs.sees (o : Outputs S) (hi : i ≠ 0) :
    ∃ f ∈ S, Present (χ i) (diag f) := by
  obtain ⟨f,hf,t⟩ := o (port i)
  exact ⟨f,hf,by rw [← visible_port i hi];exact t.projection⟩

theorem need (h : History S G P) (o : Outputs S) (a : Assigned G w) :
    Demand (Allowed P w) (extra w) := by
  intro i hi
  by_contra bad
  let safe (f : Wire) := (Old (Allowed P w) i (diag f) ∨ Line (extra w) (diag f)) ∧
    ¬Present (χ i) (diag f)
  have basic {f : Wire} (hf : Plain (Allowed P w) (diag f)) : safe f :=
    ⟨.inl (hf.old hi),(hf.old hi).no_one⟩
  obtain ⟨f,hf,hf'⟩ := o.sees hi
  suffices all : ∀ f ∈ S, safe f from (all f hf).2 hf'
  refine h.induct safe (fun _ hs => basic (diag_source hs)) ?_ ?_
  · intro b c u v _ _ hg hu hv
    have no : ¬Present (χ i) (diag (b • u + c • v)) := by
      rw [diag_add]
      exact fun hx => bad (necessary hi hx
        (hu.1.imp (fun h => h.scale b) (fun h => h.scale b))
        (hv.1.imp (fun h => h.scale c) (fun h => h.scale c)))
    refine ⟨?_,no⟩
    rcases a _ hg with ⟨j,t⟩|e
    · have p := t.projection
      rcases visible_cases j with z|⟨k,_,hk⟩
      · obtain ⟨s,_,hs⟩ := p
        rw [hs,z,smul_zero]
        exact .inl (Old.zero hi _)
      rw [hk] at p
      exact .inl (.inl ⟨k,fun e => no (e ▸ p),p.line⟩)
    rw [e]
    by_cases ha : IsAffineForm w
    · exact .inl ((diag_affine ha).old hi)
    exact .inr ⟨1,by rw [extra,ite_eq_right ha,one_smul]⟩
  intro u v hu hv au av hp _ _
  rcases diag_product h a hu hv au av hp with plain|⟨ha,line⟩
  · exact basic plain
  refine ⟨.inr line,fun p => p.mixed hi _ ?_ line⟩
  rw [extra,ite_eq_left ha]
  exact square_nonneg w

theorem spare_nonaffine (h : History S G P) (o : Outputs S) (a : Assigned G w) :
    ¬IsAffineForm w := by
  intro hw
  obtain ⟨i,_,v⟩ := (need h o a).flip
  rw [extra,ite_eq_left hw] at v
  exact no_positive v (square_nonneg w)

end QuaternionComplexity.Rot
