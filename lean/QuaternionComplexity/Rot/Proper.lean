import QuaternionComplexity.Rot.Degree

/-! Interpret all multiplications by constant polynomials as
scalings. The remaining multiplication operands are affine. -/
noncomputable section
namespace QuaternionComplexity.Rot
open MvPolynomial Finset
open scoped Classical

variable {m p g : ℕ} {F : Type*} [Field F] [CharZero F]
    {S : Set Wire} {G P : Finset Wire} {u v : Wire}

theorem History.scale_left (h : History S G P) (hv : v ∈ S) {c : ℚ} (hc : ∀ x, u x = c) :
    History (insert (u*v) S) (insert (u*v) G) P := by
  have e : u*v = c • v + (0 : ℚ) • v := by funext x;simp [hc]
  rw [e]
  exact h.gate _ _ hv hv

theorem History.scale_right (h : History S G P) (hu : u ∈ S) {c : ℚ} (hc : ∀ x, v x = c) :
    History (insert (u*v) S) (insert (u*v) G) P := by
  rw [mul_comm]
  exact h.scale_left hu hc

def unitWires (s : Net 5 m p g) := wires withOne s

theorem constant_wire {s : Net 5 m p g} {i}
    (ht : (s.ambient i).totalDegree = 0) :
    ∀ x : V, s.run (withOne x) i = (s.ambient i).coeff 0 := by
  intro x
  rw [← s.ambient_eval]
  exact (congrArg (eval x) (totalDegree_eq_zero_iff_eq_C.mp ht)).trans (eval_C ..)

theorem affine_wire {s : Net 5 m p g} {i} (h : affinePoly (s.ambient i)) :
    IsAffineForm (fun x : V => s.run (withOne x) i) := by
  simpa only [affinePoly,Net.ambient_eval] using h

theorem proper_history (s : Net 5 m p g) (h : s.quadratic) :
    ∃ G P, History (unitWires s) G P ∧ G.card + s.proper ≤ p+g ∧ P.card ≤ s.proper := by
  have cons {k} (f : Wire) (t : V → Vec k ℚ) :
      (Set.range fun i x => (Fin.cons (f x) (t x) : Vec (k+1) ℚ) i) =
        insert f (Set.range (fun i x => t x i)) := by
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
    refine ⟨_,_,.start ?_,by simp [Net.proper],by simp [Net.proper]⟩
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact .inl ⟨0,rfl⟩
    · exact .inl ⟨1,rfl⟩
    · exact .inl ⟨2,rfl⟩
    · exact .inl ⟨3,rfl⟩
    exact .inr rfl
  | @gate m p g s a i b j ih =>
    have old : s.quadratic := fun k => by simpa only [Net.ambient,Fin.cons_succ] using h k.succ
    obtain ⟨G,P,t,hg,hp⟩ := ih old
    have weight (w : Weight) (x : ℚ) : w.act 1 * x = w.act x := by
      cases w <;> norm_num [Weight.act] <;> ring
    have e : (fun k x => (s.gate a i b j).run (withOne x) k) =
        (fun k (x : V) => (Fin.cons (a.act 1 * s.run (withOne x) i + b.act 1 * s.run (withOne x) j)
          (s.run (withOne x)) : Vec (m+1) ℚ) k) := by
      funext k x
      rw [Net.run,weight,weight]
    rw [unitWires,wires,e,cons,Net.proper]
    refine ⟨_,_,t.gate (a.act 1) (b.act 1) ⟨i,rfl⟩ ⟨j,rfl⟩,?_,hp⟩
    exact (Nat.add_le_add (card_insert_le ..) le_rfl).trans (by omega)
  | @mul m p g s i j ih =>
    have old : s.quadratic := fun k => by simpa only [Net.ambient,Fin.cons_succ] using h k.succ
    obtain ⟨G,P,t,hg,hp⟩ := ih old
    rw [unitWires,wires,show (fun k x => (s.mul i j).run (withOne (F := ℚ) x) k) =
      (fun k x => (Fin.cons (s.run (withOne x) i * s.run (withOne x) j)
        (s.run (withOne x)) : Vec (m+1) ℚ) k) from rfl,cons,Net.proper]
    let u : Wire := fun x => s.run (withOne x) i
    let v : Wire := fun x => s.run (withOne x) j
    have hu : u ∈ unitWires s := ⟨i,rfl⟩
    have hv : v ∈ unitWires s := ⟨j,rfl⟩
    split
    next z =>
      have hx : History (insert (u*v) (unitWires s)) (insert (u*v) G) P := by
        rcases z with a|b
        · exact t.scale_left hv (constant_wire a)
        exact t.scale_right hu (constant_wire b)
      have := card_insert_le (u*v) G
      exact ⟨_,_,hx,by omega,hp⟩
    next nz =>
      have e : (s.ambient i * s.ambient j).totalDegree ≤ 2 := h 0
      obtain ⟨x,y⟩ := product_affine e (not_or.mp nz).1 (not_or.mp nz).2
      exact ⟨_,_,t.mul hu hv (affine_wire x) (affine_wire y),by omega,
        (card_insert_le ..).trans (by omega)⟩

theorem proper_extract {k : ℕ} (a : UnitQuadraticAt F m k) :
    ∃ S G P, History S G P ∧ G.card ≤ k ∧ P.card ≤ m ∧ Outputs S := by
  obtain ⟨p,g,c,h,rfl,he,hc⟩ := a
  obtain ⟨G,P,t,hg,hp⟩ := proper_history c.steps h
  refine ⟨_,_,_,t,by omega,hp,fun i => ⟨_,⟨(c.ports i).2,rfl⟩,?_⟩⟩
  have out (x : V) (hx : sphere x) := congrFun (output_descend (cast_input (F := F))
    c x (hc _ (cast_unit x hx))) i
  by_cases ht : (c.ports i).1 = true
  · refine ⟨-1,by decide,?_⟩
    intro x hx
    have e := out x hx
    simp [Program.run,signed,ht] at e
    simpa using neg_eq_iff_eq_neg.mp e
  exact ⟨1,by decide,fun x hx => by simpa [Program.run,signed,ht] using out x hx⟩

end QuaternionComplexity.Rot
