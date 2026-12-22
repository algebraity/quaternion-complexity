import QuaternionComplexity.Hamilton.Ten

/-! A budget of three gates at eleven products forces a connected
stage. Counts refer to occurrences, so no normalization of parallel
or unused wires is needed. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset
open scoped Classical

/-- An input-first description of a pool extension. -/
inductive Extend : ℕ → Set V → Set V → Prop where
  | done {S} : Extend 0 S S
  | gate {g S T u v w} : u ∈ S → v ∈ S → Mix u v w → Extend g (insert w S) T →
      Extend (g+1) S T

variable {S T : Set V} {n g l : ℕ} {d : Decomp n} {u v w : V}

theorem Extend.prepend (h : Extend l S T) (p : Pool g S) :
    Extend (g+l) (Set.range basis) T := by
  induction p generalizing l with
  | start => simpa using h
  | @gate k S x y _ hx hy ih =>
    obtain ⟨a,ha,u,hu,rfl⟩ := hx
    obtain ⟨b,hb,v,hv,rfl⟩ := hy
    rw [Nat.add_right_comm]
    exact ih (.gate hu hv ⟨a,b,ha,hb,rfl⟩ h)

theorem Bank.extension (B : Bank d g) : Extend g (Set.range basis) B.nodes :=
  Extend.prepend .done B.pool

theorem Extend.unfold (h : Extend (g+1) S T) :
    ∃ u ∈ S, ∃ v ∈ S, ∃ w, Mix u v w ∧ Extend g (insert w S) T := by
  cases h with
  | gate hu hv hm h => exact ⟨_,hu,_,hv,_,hm,h⟩

theorem Extend.zero (h : Extend 0 S T) : T = S := by cases h; rfl

theorem Extend.last (h : Extend 1 S T) :
    ∃ u ∈ S, ∃ v ∈ S, ∃ w, Mix u v w ∧ T = insert w S := by
  obtain ⟨u,hu,v,hv,w,hm,he⟩ := h.unfold
  exact ⟨u,hu,v,hv,w,hm,he.zero⟩

namespace Bank
variable (B : Bank d g)

theorem line3 (hn : n = 11) (hg : g ≤ 3) (z : V) (S : Finset V) (hs : S ⊆ B.nodes)
    (hz : ∀ v ∈ S, Inside ![z] v) : ∑ v ∈ S, B.occ v ≤ 3 := by
  by_contra! hm
  have hi := B.cap _ S hz
  change (∑ v ∈ S, B.occ v) + 7 ≤ n at hi
  have outside (u) (hu : u ∈ B.nodes \ S) : B.occ u ≤ 1 := by
    have hc := B.cap ![z,u] (insert u S) (by
      intro v hv
      rcases mem_insert.mp hv with rfl|hv
      · exact Inside.elem _ 1
      intro x hx
      exact hz v hv x (fun i => by fin_cases i; exact hx 0))
    rw [sum_insert (mem_sdiff.mp hu).2] at hc
    change B.occ u + (∑ v ∈ S, B.occ v) + 6 ≤ n at hc
    omega
  have bound := sum_le_card_nsmul _ _ _ outside
  rw [smul_eq_mul,mul_one,card_sdiff_of_subset hs] at bound
  have e := sum_sdiff hs (f := B.occ)
  rw [B.total B.subset] at e
  have left : 0 < S.card := card_pos.mpr (by
    by_contra h
    simp [not_nonempty_iff_eq_empty.mp h] at hm)
  have := B.card
  have := e.symm.le.trans (Nat.add_le_add_right bound (∑ v ∈ S, B.occ v))
  omega

theorem no_split (hn : n = 11) (hg : g ≤ 3) (p q r z : V)
    (h : ∀ v ∈ B.nodes, Inside ![p,q,r] v ∨ Inside ![z] v) : False := by
  let A := B.nodes.filter (Inside ![z])
  have sub : A ⊆ B.nodes := filter_subset _ _
  have ha := B.line3 hn hg z A sub (fun _ hv => (mem_filter.mp hv).2)
  have hb := B.cap ![p,q,r] (B.nodes \ A) (by
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
    exact (h _ hv).resolve_right (fun e => hv' (mem_filter.mpr ⟨hv,e⟩)))
  change (∑ v ∈ B.nodes \ A, B.occ v) + 4 ≤ n at hb
  have e := sum_sdiff sub (f := B.occ)
  rw [B.total B.subset] at e
  omega

theorem no_planes (hn : n = 11) (p q r z : V)
    (h : ∀ v ∈ B.nodes, Inside ![p,q] v ∨ Inside ![r,z] v) : False := by
  have hb := B.cover (k := 5) (univ : Finset (Fin 2)) ![![p,q],![r,z]] (by
    intro v hv
    rcases h v hv with he|he
    · exact ⟨0,mem_univ _,he⟩
    exact ⟨1,mem_univ _,he⟩) (by simp [hn,required])
  simp [hn] at hb

end Bank
end QuaternionComplexity.H
