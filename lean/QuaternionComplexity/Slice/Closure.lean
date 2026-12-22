import QuaternionComplexity.Slice.Term
import QuaternionComplexity.Shape.Triple

/-! In the few cases where all five gates have to supply prescribed
directions, each direction must have a first occurrence. Its two
inputs come from the other directions or the original axes. -/
namespace QuaternionComplexity.Slice
open Imag R3 Finset

def sources : Finset ℕ := {0,1,3,9,27}

def Available (D : Finset ℕ) (z : ℕ) :=
  z ∈ sources ∨ ∃ a ∈ D, ∃ b ∈ D, a ≠ z ∧ b ≠ z ∧ ∃ s, z = join4 a b s

def LabelsOf (S : Set H.V) (D : Finset ℕ) :=
  ∀ x ∈ S, ∃ v, Reduce x v ∧ label v ∈ D

variable {k z : ℕ} {D E : Finset ℕ} {S : Set H.V} {x : H.V} {A : Set W}

theorem LabelsOf.ready (h : LabelsOf S D) (hx : Ready S x) :
    ∃ u, Reduce x u ∧ label u ∈ D := by
  obtain ⟨a,ha,y,hy,rfl⟩ := hx
  obtain ⟨u,hu,hm⟩ := h _ hy
  obtain ⟨b,hb,hr⟩ := Mod3.scale ha
  exact ⟨_,Reduce.scale hr hu,by rw [label_smul (.inr rfl) hb];exact hm⟩

theorem Available.mono (h : Available D z) (sub : D ⊆ E) : Available E z := by
  rcases h with h|⟨a,ha,b,hb,r⟩
  · exact .inl h
  exact .inr ⟨a,sub ha,b,sub hb,r⟩

theorem reachable (h : Pool k S) :
    ∃ D, D.card ≤ 5+k ∧ sources ⊆ D ∧ LabelsOf S D ∧ ∀ z ∈ D, Available D z := by
  induction h with
  | start =>
    refine ⟨sources,by decide,Subset.rfl,?_,fun _ h => .inl h⟩
    rintro _ ⟨i,rfl⟩
    exact ⟨_,Reduce.axis i,by rw [axis_label (.inr rfl)];revert i;decide⟩
  | @gate k U x y p hx hy ih =>
    obtain ⟨D,hd,hs,hw,ha⟩ := ih
    obtain ⟨u,hu,hi⟩ := hw.ready hx
    obtain ⟨v,hv,hj⟩ := hw.ready hy
    let z := label (u+v)
    have sub := subset_insert z D
    refine ⟨insert z D,(card_insert_le ..).trans (by omega),hs.trans sub,?_,?_⟩
    · intro r hr
      rcases Set.mem_insert_iff.mp hr with rfl|hr
      · exact ⟨_,hu.add hv,mem_insert_self ..⟩
      obtain ⟨w,hw',he⟩ := hw _ hr
      exact ⟨_,hw',sub he⟩
    intro m hm
    by_cases e : m ∈ D
    · exact (ha m e).mono sub
    have eq := (mem_insert.mp hm).resolve_right e
    subst m
    have hjn : Shape.Link u v (u+v) := ⟨1,1,one_ne_zero,one_ne_zero,by simp⟩
    exact .inr ⟨_,sub hi,_,sub hj,fun hz => e (hz ▸ hi),fun hz => e (hz ▸ hj),hjn.value⟩

def Blocked (E : Finset ℕ) (z : ℕ) :=
  #(E ∪ sources) = 10 ∧ z ∈ E ∧ z ∉ sources ∧
    ∀ a ∈ E ∪ sources, ∀ b ∈ E ∪ sources, a ≠ z → b ≠ z →
      ∀ s, z ≠ join4 a b s

instance (E z) : Decidable (Blocked E z) := by unfold Blocked;infer_instance

theorem obstruction (h : Held A k) (hk : k ≤ 5) (he : Blocked E z)
    (hp : ∀ i ∈ E, Present A i) : False := by
  obtain ⟨S,p,ha⟩ := h
  obtain ⟨D,hd,hs,hw,hm⟩ := reachable p
  have sub : E ⊆ D := by
    intro i hi
    rcases hp i hi with rfl|⟨v,hv,rfl⟩
    · exact hs (by decide)
    rcases ha v hv with rfl|⟨x,hx,hv'⟩
    · rw [(zero_label (.inr rfl) _).mpr rfl];exact hs (by decide)
    obtain ⟨_,hu,hj⟩ := hw.ready hx
    rwa [hu.unique hv'] at hj
  have eq : E ∪ sources = D :=
    eq_of_subset_of_card_le (union_subset sub hs) (by rw [he.1];omega)
  rcases hm z (sub he.2.1) with hz|⟨a,ha,b,hb,h₁,h₂,t,hz⟩
  · exact he.2.2.1 hz
  exact he.2.2.2 _ (eq.symm ▸ ha) _ (eq.symm ▸ hb) h₁ h₂ t hz

end QuaternionComplexity.Slice
