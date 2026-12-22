import QuaternionComplexity.Hamilton.Pencil

/-! Bounds on the number of factors lying in a line, a plane, or a
hyperplane. They count occurrences, including repeated factors, even if
a factor is zero. -/
namespace QuaternionComplexity.H
noncomputable section
open Finset

variable {n m g : ℕ} {d : Decomp n}

def Inside (U : Fin m → V) (v : V) := ∀ x, Flat U x → pairing v x = 0

theorem Inside.elem (U : Fin m → V) (i) : Inside U (U i) := fun _ h => h i

theorem Inside.scale {U : Fin m → V} {v : V} (h : Inside U v) (c : ℚ) :
    Inside U (c • v) := fun _ hx => by simp [h _ hx]

theorem Inside.add {U : Fin m → V} {v w : V} (h : Inside U v) (k : Inside U w) :
    Inside U (v+w) := fun _ hx => by simp [pairing_add_left,h _ hx,k _ hx]

theorem Inside.zero (U : Fin m → V) : Inside U 0 := fun _ _ => zero_pairing _

def required (m : ℕ) : ℕ :=
  match m with
  | 0 => 8
  | 1 => 7
  | 2 => 6
  | 3 => 4
  | _ => 0

theorem left_cap (d : Decomp n) (U : Fin m → V) (T : Finset (Fin n))
    (h : ∀ i ∈ T, Inside U (d.a i)) : T.card + required m ≤ n := by
  have hb : Block d U (LinearMap.id : V →ₗ[ℚ] V) (univ \ T) := by
    intro x hx y i hi
    exact .inl (h i (by simpa using hi) x hx)
  have hr : required m ≤ (univ \ T).card := by
    match m with
    | 0 => exact hb.four Function.injective_id rfl (by decide)
    | 1 => exact hb.three Function.injective_id (by decide) (by decide)
    | 2 => exact hb.pencil Function.injective_id (by decide) (by decide)
    | 3 => exact hb.lower Function.injective_id (by decide)
    | _+4 => exact Nat.zero_le _
  have e := card_sdiff_add_card_eq_card (subset_univ T)
  rw [card_univ,Fintype.card_fin] at e
  omega

theorem slice_cap (d : Decomp n) (x : V) (hx : x ≠ 0) (T : Finset (Fin n))
    (h : ∀ i ∈ T, pairing (d.a i) x = 0) : T.card + 4 ≤ n := by
  have hr : 4 ≤ Fintype.card ↥(univ \ T) := by
    apply rank_of_pairings (fun t : ↥(univ \ T) => d.b t.val)
    intro y hy
    apply cancel hx
    apply d.vanish
    intro i
    by_cases hi : i ∈ T
    · exact .inl (h i hi)
    exact .inr (hy ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩)
  have e := card_sdiff_add_card_eq_card (subset_univ T)
  rw [card_univ,Fintype.card_fin] at e
  rw [Fintype.card_coe] at hr
  omega

/-- A choice of wire for each occurrence, without identifying parallel
wires. Rescaling a selected wire freely relaxes the model for counting. -/
structure Bank (d : Decomp n) (g : ℕ) where
  nodes : Finset V
  pool : Pool g (nodes : Set V)
  card : nodes.card ≤ 4 + g
  wire : Fin n → V
  mem : ∀ i, wire i ∈ nodes
  repr : ∀ i, ∃ c : ℚ, d.a i = c • wire i

theorem bank (h : Supply d.a g) : Nonempty (Bank d g) := by
  classical
  obtain ⟨S,p,hs⟩ := h
  have adm {g : ℕ} {S : Set V} (p : Pool g S) :
      ∃ U : Finset V, (U : Set V) = S ∧ U.card ≤ 4+g := by
    induction p with
    | start =>
      exact ⟨univ.image basis,by simp,card_image_le.trans (by simp)⟩
    | @gate k A u v _ _ _ ih =>
      obtain ⟨U,rfl,hU⟩ := ih
      exact ⟨insert (u+v) U,by simp,(card_insert_le _ _).trans (by omega)⟩
  obtain ⟨U,rfl,hU⟩ := adm p
  choose a _ v hv he using hs
  exact ⟨⟨U,p,hU,v,hv,fun i => ⟨a i,he i⟩⟩⟩

namespace Bank

variable (B : Bank d g)
def used := univ.image B.wire
def occ (v : V) := #{i | B.wire i = v}
def terms (S : Finset V) : Finset (Fin n) := {i | B.wire i ∈ S}

theorem in_used (i) : B.wire i ∈ B.used := mem_image_of_mem _ (mem_univ _)
theorem subset : B.used ⊆ B.nodes := by
  intro w hw
  obtain ⟨i,_,rfl⟩ := mem_image.mp hw
  exact B.mem i

theorem pos (v : V) : 0 < B.occ v ↔ v ∈ B.used := by
  simp [occ,card_pos,Finset.Nonempty,used]

theorem mass (S : Finset V) : ∑ v ∈ S, B.occ v = (B.terms S).card :=
  sum_card_fiberwise_eq_card_filter univ S B.wire

theorem total {S : Finset V} (h : B.used ⊆ S) : ∑ v ∈ S, B.occ v = n := by
  rw [B.mass,terms]
  simp [show ∀ i, B.wire i ∈ S from fun i => h (B.in_used i)]

theorem cap (U : Fin m → V) (S : Finset V) (h : ∀ v ∈ S, Inside U v) :
    (∑ v ∈ S, B.occ v) + required m ≤ n := by
  rw [B.mass]
  apply left_cap d U
  intro i hi
  obtain ⟨c,e⟩ := B.repr i
  rw [e]
  exact (h _ (mem_filter.mp hi).2).scale c

theorem slice (x : V) (hx : x ≠ 0) (S : Finset V) (h : ∀ v ∈ S, pairing v x = 0) :
    (∑ v ∈ S, B.occ v) + 4 ≤ n := by
  rw [B.mass]
  apply slice_cap d x hx
  intro i hi
  obtain ⟨c,e⟩ := B.repr i
  rw [e,pairing_smul_left,h _ (mem_filter.mp hi).2,mul_zero]

theorem one (v : V) : B.occ v + 7 ≤ n := by
  have := B.cap ![v] {v} (by simp; exact Inside.elem _ 0)
  simpa [required] using this

theorem two {v w : V} (hne : v ≠ w) : B.occ v + B.occ w + 6 ≤ n := by
  have := B.cap ![v,w] {v,w} (by
    simp
    exact ⟨Inside.elem _ 0,Inside.elem _ 1⟩)
  simpa [required,hne] using this

theorem cover {ι : Type*} {k : ℕ} (X : Finset ι) (U : ι → Fin m → V)
    (h : ∀ v ∈ B.nodes, ∃ i ∈ X, Inside (U i) v) (hk : n ≤ k + required m) :
    n ≤ X.card*k := by
  classical
  let T (i : ι) := univ.filter fun t => Inside (U i) (d.a t)
  have sub : (univ : Finset (Fin n)) ⊆ X.biUnion T := by
    intro t _
    obtain ⟨i,hi,hv⟩ := h _ (B.mem t)
    obtain ⟨c,e⟩ := B.repr t
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,by rw [e]; exact hv.scale c⟩⟩
  have c := (card_le_card sub).trans card_biUnion_le
  have b := sum_le_card_nsmul X (fun i => (T i).card) k (fun i _ => by
    have := left_cap d (U i) (T i) (fun _ ht => (mem_filter.mp ht).2)
    omega)
  simpa using c.trans b

end Bank
end
end QuaternionComplexity.H
