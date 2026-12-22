import QuaternionComplexity.Restriction

namespace QuaternionComplexity
open Finset
open scoped Classical

/-- Even allowing the scalar zero, distinct indices are never parallel. -/
def Separate {n D : ℕ} {F : Type*} [Field F] (a : Fin n → Vec D F) : Prop :=
  ∀ i j (c : F), a i = c • a j → i = j

variable {I D n g : ℕ} {F : Type*} [Field F]

theorem Separate.ne_zero {a : Fin n → Vec D F} (h : Separate a) (h₂ : 2 ≤ n) (i) :
    a i ≠ 0 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr h₂
  obtain ⟨j,hj⟩ := exists_ne i
  intro hi
  exact hj (h i j 0 (by rw [hi,zero_smul])).symm

theorem Separate.count {a : Fin n → Vec D F} (h : Separate a)
    (U : Finset (Vec D F)) (ready : ∀ i, ∃ v ∈ U, ∃ c : F, c ≠ 0 ∧ a i = c • v) :
    n ≤ U.card := by
  choose v hv c hc he using ready
  let f : Fin n → U := fun i => ⟨v i,hv i⟩
  have hi : Function.Injective f := by
    intro i j hij
    have heq : v i = v j := congrArg Subtype.val hij
    apply h i j (c i * (c j)⁻¹)
    rw [he i,he j,heq,mul_smul,inv_smul_smul₀ (hc j)]
  simpa using Fintype.card_le_of_injective f hi

/-- All wires can be accounted for by axes and a set of at most one extra
vector per gate. A gate which duplicates an earlier wire is harmless. -/
theorem Pool.extras {S : Set (Vec I ℚ)} (h : Pool g S) :
    ∃ U : Finset (Vec I ℚ), U.card ≤ g ∧ ∀ u ∈ S, (∃ j, u = basis j) ∨ u ∈ U := by
  induction h with
  | start =>
    refine ⟨∅,by simp,?_⟩
    rintro _ ⟨i,rfl⟩
    exact .inl ⟨i,rfl⟩
  | @gate g S u v _ _ _ ih =>
    obtain ⟨U,hU,hu⟩ := ih
    refine ⟨insert (u+v) U,(card_insert_le _ _).trans (Nat.add_le_add_right hU 1),?_⟩
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl|hw
    · exact .inr (mem_insert_self _ _)
    exact (hu w hw).imp_right (fun h => mem_insert_of_mem h)

theorem Supply.project_count {a : Fin n → Vec I ℚ} (h : Supply a g)
    (P : Vec I ℚ → Vec D ℚ)
    (hs : ∀ c : ℚ, ∀ v, P (c • v) = c • P v)
    (hb : ∀ j, P (basis j) = 0 ∨ ∃ k, P (basis j) = basis k)
    (h₂ : 2 ≤ n) (sep : Separate (fun i => P (a i))) : n ≤ D + g := by
  obtain ⟨S,hS,ha⟩ := h
  obtain ⟨U,hU,hu⟩ := hS.extras
  let B := univ.image (basis (D := D))
  have hB : B.card ≤ D := card_image_le.trans (by simp)
  apply (sep.count (B ∪ U.image P) _).trans
  · exact (card_union_le _ _).trans (Nat.add_le_add hB (card_image_le.trans hU))
  intro i
  obtain ⟨c,hc,v,hv,he⟩ := ha i
  have e : P (a i) = c • P v := by rw [he,hs]
  refine ⟨P v,?_,c,hc.ne,e⟩
  rcases hu v hv with ⟨j,rfl⟩|h
  · rcases hb j with hj|⟨k,hk⟩
    · exact False.elim (sep.ne_zero h₂ i (by rw [e,hj,smul_zero]))
    exact mem_union_left _ (mem_image.mpr ⟨k,mem_univ _,hk.symm⟩)
  exact mem_union_right _ (mem_image_of_mem _ h)

theorem Supply.count {a : Fin n → Vec D ℚ} (h : Supply a g)
    (h₂ : 2 ≤ n) (sep : Separate a) : n ≤ D + g :=
  h.project_count id (fun _ _ => rfl) (fun i => .inr ⟨i,rfl⟩) h₂ sep

theorem Supply.scale {a : Fin n → Vec D ℚ} (h : Supply a g) {c : ℚ} (hc : Scale c) :
    Supply (fun i => c • a i) g := by
  obtain ⟨S,hS,ha⟩ := h
  exact ⟨S,hS,fun i => (ha i).scale hc⟩

end QuaternionComplexity
