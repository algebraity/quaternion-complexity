import QuaternionComplexity.Rot.Obligation

/-! The extra gate, if present, must make the one-sign change at a
missing square. No such change can be produced before the diagonal
outputs, and none of those outputs can be produced first either. -/
namespace QuaternionComplexity.Rot

variable {A : Fin 4 → Prop} {x y : V} {i : Fin 4}
variable {S : Set Wire} {G P : Finset Wire}

theorem Plain.agrees (h : Plain A x) (mi : ¬A i) :
    ∃ j, ∀ l, l ≠ j → x i = x l := by
  rcases h with ⟨c,rfl⟩|⟨j,hj,c,rfl⟩
  · exact ⟨i,by intro l _;simp [χ_zero]⟩
  have ne : j ≠ i := fun e => mi (e ▸ hj)
  exact ⟨j,by intro l hl;simp [axis,ne,hl.symm]⟩

theorem Plain.no_flip (a : Plain A x) (b : Plain A y) (mi : ¬A i) :
    ¬Present (flip i) (x+y) := by
  obtain ⟨j,hj⟩ := a.agrees mi
  obtain ⟨k,hk⟩ := b.agrees mi
  obtain ⟨l,li,lj,lk⟩ := skipThree i j k
  rintro ⟨s,hs,eq⟩
  have e : (x+y) i = (x+y) l := by simp [hj l lj,hk l lk]
  rw [eq] at e
  simp [flip_val,li.symm] at e
  exact hs (by linarith)

theorem all_axes {w} (h : History S G P) (o : Outputs S) (a : Assigned G w) :
    ∀ i, Has P i := by
  have hw := spare_nonaffine h o a
  obtain ⟨k,other,v⟩ := (need h o a).flip
  rw [extra,ite_eq_right hw] at v
  suffices full : Allowed P w k by
    intro i
    by_cases hi : i = k
    · subst i;exact full.resolve_right hw
    exact (other i hi).resolve_right hw
  by_contra missing
  have all : ∀ u ∈ S, Plain (Allowed P w) (diag u) := by
    refine h.induct (fun u => Plain (Allowed P w) (diag u)) (fun _ => diag_source) ?_ ?_
    · intro b c u v' _ _ hg hu hv
      rw [diag_add]
      rcases a _ hg with ⟨j,t⟩|e
      · have p := t.projection
        rw [diag_add] at p
        rcases visible_cases j with z|⟨i,hi,he⟩
        · obtain ⟨s,_,hs⟩ := p
          rw [hs,z,smul_zero]
          exact Plain.zero _
        rw [he] at p
        exact (((hu.scale _).old hi).no_add ((hv.scale _).old hi) p).elim
      have p : Present (flip k) (b • diag u + c • diag v') := by rw [← diag_add,e];exact v
      exact ((hu.scale b).no_flip (hv.scale c) missing p).elim
    intro u z hu hz au az hp _ _
    exact (diag_product h a hu hz au az hp).resolve_right (fun ht => hw ht.1)
  obtain ⟨u,hu,tu⟩ := o.sees (i := 1) (by decide)
  exact ((all u hu).old (i := 1) (by decide)).no_one tu

theorem gate_bounds (h : History S G P) (o : Outputs S) :
    10 ≤ G.card ∧ (P.card ≤ 9 → 11 ≤ G.card) := by
  by_cases small : G.card ≤ 10
  · obtain ⟨w,a,hz⟩ := spare h o small
    have large : ¬ G.card ≤ 9 := fun le =>
      spare_nonaffine h o a (by rw [hz le];exact ⟨0,0,by simp⟩)
    refine ⟨by omega,fun hp => ?_⟩
    obtain ⟨i,hi⟩ := missing h o hp
    exact (hi (all_axes h o a i)).elim
  omega

end QuaternionComplexity.Rot

namespace QuaternionComplexity

theorem unitRotation_bounds {F : Type*} [Field F] [CharZero F] {p g : ℕ}
    (a : UnitRotationAt F p g) : (9 ≤ p ∧ 11 ≤ g) ∨ (10 ≤ p ∧ 10 ≤ g) := by
  obtain ⟨S,G,P,h,hg,hp,o⟩ := Rot.extract a
  have := Rot.products h o
  have := Rot.gate_bounds h o
  omega

end QuaternionComplexity
