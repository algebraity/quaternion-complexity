import QuaternionComplexity.Ledger

/-! Project a family of products modulo independent outputs. The
projection is arbitrary and can, for example, restrict to a set of tests. -/
noncomputable section
namespace QuaternionComplexity
open Submodule Module

theorem compress {V W ι : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    [Fintype ι] {d : ℕ} (p : V →ₗ[ℚ] W) (v : ι → V) (u : Fin d → V)
    (hu : LinearIndependent ℚ u) (he : ∀ i, p (u i) = 0)
    (hs : ∀ i, u i ∈ span ℚ (Set.range v)) {y : V} (hy : y ∈ span ℚ (Set.range v)) :
    ∃ k, k+d ≤ Fintype.card ι ∧ ∃ (f : Fin k → ι) (c : Fin k → ℚ),
      ∑ i, c i • p (v (f i)) = p y := by
  classical
  let U := span ℚ (Set.range v)
  have : Module.Finite ℚ U := Module.Finite.span_of_finite ℚ (Set.finite_range v)
  let q := p.domRestrict U
  have hc : finrank ℚ U ≤ Fintype.card ι := finrank_range_le_card v
  let vk : Fin d → LinearMap.ker q :=
    fun i => ⟨⟨u i,hs i⟩, LinearMap.mem_ker.mpr (he i)⟩
  have hli : LinearIndependent ℚ vk :=
    LinearIndependent.of_comp (U.subtype.comp (LinearMap.ker q).subtype) hu
  have hd : d ≤ finrank ℚ (LinearMap.ker q) := by
    simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank
  have hdim := q.finrank_range_add_finrank_ker
  have hr : LinearMap.range q = span ℚ (Set.range (p ∘ v)) := by
    rw [show q = p.domRestrict U from rfl, LinearMap.range_domRestrict]
    simp only [U,map_span,Set.range_comp]
  obtain ⟨κ,a,ha,hsp,hind⟩ := exists_linearIndependent' ℚ (p ∘ v)
  let : Fintype κ := Fintype.ofInjective a ha
  have hf : finrank ℚ (LinearMap.range q) = Fintype.card κ := by
    rw [hr,← hsp,finrank_span_eq_card hind]
  have hs' : p y ∈ span ℚ (Set.range ((p ∘ v) ∘ a)) := by
    rw [hsp,← hr]
    exact ⟨⟨y,hy⟩,rfl⟩
  obtain ⟨c,hc'⟩ := (mem_span_range_iff_exists_fun ℚ).mp hs'
  let e := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ,by omega,a ∘ e,c ∘ e,?_⟩
  exact (Equiv.sum_comp e (fun i => c i • p (v (a i)))).trans hc'

variable {n m : ℕ} {z : Pol n → Prop} {S : Set (Pol n)} {G P : Finset (Pol n)}

def space (P : Finset (Pol n)) := span ℚ (Set.range (fun i : P => quad i.val))

theorem Ledger.spans (t : Ledger z m S G P) {w : Pol n} (hw : w ∈ S) :
    quad w ∈ space P := by
  induction t generalizing w with
  | start =>
    obtain ⟨_,rfl⟩ := hw
    rw [quad_X]
    exact Submodule.zero_mem _
  | gate _ _ _ hu hv _ ih | merge _ _ _ hu hv _ _ _ ih =>
    rcases Set.mem_insert_iff.mp hw with rfl|hw
    · rw [mix,quad_add,quad_scale,quad_scale]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (ih hu))
        (Submodule.smul_mem _ _ (ih hv))
    exact ih hw
  | @mul m S G P u v _ _ _ ih =>
    rcases Set.mem_insert_iff.mp hw with rfl|hw
    · exact subset_span ⟨⟨_,Finset.mem_insert_self _ _⟩,rfl⟩
    have h : space P ≤ space (insert (u*v) P) := by
      apply span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨⟨_,Finset.mem_insert_of_mem i.property⟩,rfl⟩
    exact h (ih hw)

theorem Ledger.output_mem (t : Ledger z m S G P) {w : Pol n} (hw : Out S w) :
    quad w ∈ space P := by
  rcases hw with h|h
  · exact t.spans h
  simpa using (space P).neg_mem (t.spans h)

end QuaternionComplexity
