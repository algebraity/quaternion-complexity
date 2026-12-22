import QuaternionComplexity.Polynomial

/-! A gate count that distinguishes additions joining two nonzero
contributions from all other gates. The projection can be chosen
separately for each lower bound. Recomputing a value is allowed. -/
noncomputable section
namespace QuaternionComplexity
open MvPolynomial Finset
open scoped Classical

variable {n p g m : ℕ} {S : Set (Pol n)} {G P : Finset (Pol n)} {w : Pol n}

def mix (a b : ℚ) (u v : Pol n) : Pol n := C a * u + C b * v

/-- P contains products, G contains all gates except the merges.
The counter m counts merges with multiplicity. -/
inductive Ledger (z : Pol n → Prop) :
    ℕ → Set (Pol n) → Finset (Pol n) → Finset (Pol n) → Prop where
  | start : Ledger z 0 (Set.range X) ∅ ∅
  | gate {m : ℕ} {S : Set (Pol n)} {G P : Finset (Pol n)} {u v : Pol n} (a b : ℚ) :
      Ledger z m S G P → u ∈ S → v ∈ S →
      (z u ∨ z v ∨ z (mix a b u v)) →
      Ledger z m (insert (mix a b u v) S) (insert (mix a b u v) G) P
  | merge {m : ℕ} {S : Set (Pol n)} {G P : Finset (Pol n)} {u v : Pol n} (a b : ℚ) :
      Ledger z m S G P → u ∈ S → v ∈ S →
      ¬ z u → ¬ z v → ¬ z (mix a b u v) →
      Ledger z (m+1) (insert (mix a b u v) S) G P
  | mul {m : ℕ} {S : Set (Pol n)} {G P : Finset (Pol n)} {u v : Pol n} :
      Ledger z m S G P → u ∈ S → v ∈ S →
      Ledger z m (insert (u*v) S) G (insert (u*v) P)

theorem Trace.ledger (h : Trace n p g S) (z : Pol n → Prop) :
    ∃ m G P, Ledger z m S G P ∧ G.card + m ≤ g ∧ P.card ≤ p := by
  induction h with
  | start => exact ⟨_,_,_,.start,by simp,by simp⟩
  | @gate p g A u v a b _ hu hv ih =>
    obtain ⟨m,G,P,t,hg,hp⟩ := ih
    by_cases hz : ¬z u ∧ ¬z v ∧ ¬z (mix a b u v)
    · exact ⟨_,_,_,t.merge a b hu hv hz.1 hz.2.1 hz.2.2,by omega,hp⟩
    have := card_insert_le (mix a b u v) G
    exact ⟨_,_,_,t.gate a b hu hv (by tauto),by omega,hp⟩
  | @mul p g A u v _ hu hv ih =>
    obtain ⟨m,G,P,t,hg,hp⟩ := ih
    have := card_insert_le (u*v) P
    exact ⟨_,_,_,t.mul hu hv,hg,by omega⟩

variable {z : Pol n → Prop}

theorem Ledger.cc (t : Ledger z m S G P) (hw : w ∈ S) : constantCoeff w = 0 := by
  induction t generalizing w with
  | start =>
    obtain ⟨_,rfl⟩ := hw
    simp
  | gate _ _ _ hu hv _ ih | merge _ _ _ hu hv _ _ _ ih =>
    rcases Set.mem_insert_iff.mp hw with rfl|hw
    · simp [mix,ih hu,ih hv]
    exact ih hw
  | mul _ hu _ ih =>
    rcases Set.mem_insert_iff.mp hw with rfl|hw
    · simp [ih hu]
    exact ih hw

theorem Ledger.sources (t : Ledger z m S G P) (hw : w ∈ S) (hz : z w) :
    (∃ i, w = X i) ∨ w ∈ G ∨ w ∈ P := by
  induction t generalizing w with
  | start =>
    obtain ⟨i,rfl⟩ := hw
    exact .inl ⟨i,rfl⟩
  | gate _ _ _ _ _ _ ih =>
    rcases Set.mem_insert_iff.mp hw with rfl|hw
    · exact .inr (.inl (mem_insert_self _ _))
    simp only [mem_insert]
    specialize ih hw hz
    tauto
  | merge _ _ _ _ _ _ _ hne ih =>
    rcases Set.mem_insert_iff.mp hw with rfl|hw
    · exact False.elim (hne hz)
    exact ih hw hz
  | mul _ _ _ ih =>
    rcases Set.mem_insert_iff.mp hw with rfl|hw
    · exact .inr (.inr (mem_insert_self _ _))
    simp only [mem_insert]
    specialize ih hw hz
    tauto

theorem Ledger.factor (t : Ledger z m S G P) (hw : w ∈ P) :
    ∃ u ∈ S, ∃ v ∈ S, w = u*v := by
  induction t with
  | start => simp at hw
  | gate _ _ _ _ _ _ ih | merge _ _ _ _ _ _ _ _ ih =>
    obtain ⟨u,hu,v,hv,e⟩ := ih hw
    exact ⟨_,Set.mem_insert_of_mem _ hu,_,Set.mem_insert_of_mem _ hv,e⟩
  | mul _ hu hv ih =>
    rcases mem_insert.mp hw with rfl|hw
    · exact ⟨_,Set.mem_insert_of_mem _ hu,_,Set.mem_insert_of_mem _ hv,rfl⟩
    obtain ⟨u,h₁,v,h₂,e⟩ := ih hw
    exact ⟨_,Set.mem_insert_of_mem _ h₁,_,Set.mem_insert_of_mem _ h₂,e⟩

theorem Ledger.prod_zero (t : Ledger z m S G P) (hw : w ∈ P) : lin w = 0 := by
  obtain ⟨_,hu,_,hv,rfl⟩ := t.factor hw
  exact lin_mul (t.cc hu) (t.cc hv)

theorem Ledger.must_gate (t : Ledger z m S G P) (hw : w ∈ S) (hz : z w)
    (hlin : lin w ≠ 0) (hx : ∀ i, w ≠ X i) : w ∈ G := by
  rcases t.sources hw hz with ⟨i,hi⟩|hg|hp
  · exact (hx i hi).elim
  · exact hg
  · exact (hlin (t.prod_zero hp)).elim

end QuaternionComplexity
