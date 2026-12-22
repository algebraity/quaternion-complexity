import QuaternionComplexity.Slice.Five
import QuaternionComplexity.Residue.Costs

/-! Cover a longer stage by its first four gates and at most one
additional projective direction per later gate. Extra directions are
charged only once, no matter how many products reuse them. -/
namespace QuaternionComplexity.Slice
open Imag R3 Finset

def chart := packed C44

variable {A : Set W} {S : Set H.V} {k i : ℕ} {D : Finset ℕ}

def Recorded (i : ℕ) (D : Finset ℕ) (S : Set H.V) :=
  ∀ x ∈ S, ∃ v, Reduce x v ∧ (Bit (chart.col (label v)) i ∨ label v ∈ D)

theorem Recorded.ready {x : H.V} (h : Recorded i D S) (hx : Ready S x) :
    ∃ u, Reduce x u ∧ (Bit (chart.col (label u)) i ∨ label u ∈ D) := by
  obtain ⟨a,ha,y,hy,rfl⟩ := hx
  obtain ⟨u,hu,hm⟩ := h _ hy
  obtain ⟨b,hb,hr⟩ := Mod3.scale ha
  exact ⟨_,Reduce.scale hr hu,by rw [label_smul (.inr rfl) hb];exact hm⟩

theorem record_pool (h : Pool k S) :
    ∃ i < chart.size, ∃ D : Finset ℕ, D.card ≤ k-4 ∧ Recorded i D S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨i,hi,ha⟩ := pack44 0 (by decide) _ h
    refine ⟨i,hi,∅,le_rfl,?_⟩
    intro x hx
    obtain ⟨u,hu,hb⟩ := ha x hx
    exact ⟨u,hu,.inl hb⟩
  | succ k ih =>
    by_cases small : k+1 ≤ 4
    · obtain ⟨i,hi,ha⟩ := pack44 _ small _ h
      refine ⟨i,hi,∅,Nat.zero_le _,?_⟩
      intro x hx
      obtain ⟨u,hu,hb⟩ := ha x hx
      exact ⟨u,hu,.inl hb⟩
    cases h with
    | @gate _ U x y p hx hy =>
      obtain ⟨i,hi,D,hD,ha⟩ := ih p
      obtain ⟨u,hu,_⟩ := ha.ready hx
      obtain ⟨v,hv,_⟩ := ha.ready hy
      refine ⟨i,hi,insert (label (u+v)) D,(card_insert_le ..).trans (by omega),?_⟩
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl|hw
      · exact ⟨_,hu.add hv,.inr (mem_insert_self ..)⟩
      obtain ⟨t,ht,hh⟩ := ha _ hw
      exact ⟨_,ht,hh.imp_right mem_insert_of_mem⟩

def Account (A : Set W) (k i : ℕ) (D : Finset ℕ) :=
  Held A k ∧ i < chart.size ∧ D.card ≤ k-4 ∧
    ∀ j, Present A j → Bit (chart.col j) i ∨ j ∈ D

theorem account (h : Held A k) : ∃ i D, Account A k i D := by
  obtain ⟨S,p,ha⟩ := h
  obtain ⟨i,hi,D,hD,hw⟩ := record_pool p
  refine ⟨i,D,⟨_,p,ha⟩,hi,hD,?_⟩
  have h0 : Bit (chart.col 0) i := by
    rw [show chart.col 0 = chart.all by decide +kernel]
    exact bit_range.mpr hi
  rintro _ (rfl|⟨v,hv,rfl⟩)
  · exact .inl h0
  rcases ha v hv with rfl|⟨x,hx,hr⟩
  · rw [(zero_label (.inr rfl) _).mpr rfl];exact .inl h0
  obtain ⟨_,hu,he⟩ := hw.ready hx
  rwa [hu.unique hr] at he

end QuaternionComplexity.Slice
