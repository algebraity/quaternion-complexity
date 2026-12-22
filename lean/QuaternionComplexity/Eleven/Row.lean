import QuaternionComplexity.Eleven.Pivots

/-! A block containing the third centre has four or more terms.
Otherwise a leaf label and any other noncentral label miss a common
coordinate. Testing that coordinate isolates the centre column. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset

variable {n : ℕ} {d : Decomp n}

theorem miss_axis : ∀ i j : Label, i ≠ 6 → j ≠ 6 → ¬ (i ∈ singles ∧ j ∈ singles) →
    ∃ k : Fin 4, values (axis k) i = 0 ∧ values (axis k) j = 0 := by decide +kernel

namespace Sides
variable (A : Sides d.a) (B : Sides d.b) (C : Sides d.c)

theorem four {k l} (ha : C.center ∈ A.side k) (hb : C.center ∈ B.side l) :
    4 ≤ (A.side k ∩ B.side l).card := by
  by_contra! h
  have box : Box d (A.side k) (B.side l) := ⟨A.broad _,B.broad _⟩
  have hc : C.center ∈ A.side k ∩ B.side l := mem_inter.mpr ⟨ha,hb⟩
  obtain ⟨i,j,_,hi,hj,he⟩ := tri_two box (by omega) hc
  have no : ¬ (C.tag i ∈ singles ∧ C.tag j ∈ singles) := by
    intro hs
    apply (A.compatible B C).2.no_three inter_subset_left box.lower
    rw [he]
    intro t ht
    rw [C.mem_tags]
    simp at ht
    rcases ht with rfl|rfl|rfl
    · rw [C.center_tag]; decide
    · exact hs.1
    exact hs.2
  obtain ⟨m,mi,mj⟩ := miss_axis (C.tag i) (C.tag j)
    (fun h => hi ((C.center_iff _).mp h)) (fun h => hj ((C.center_iff _).mp h)) no
  obtain ⟨nz,hz⟩ := box.columns (by omega) hc
  obtain ⟨x,hx⟩ := (Frame.bijective (d := cyc (cyc d)) C.toFrame).2 (axis m)
  change C.coords x = axis m at hx
  have e := hz x (by
    intro t ht hn
    rw [he] at ht
    simp [hn] at ht
    rw [C.eval,hx]
    rcases ht with rfl|rfl
    · rw [mi,mul_zero]
    rw [mj,mul_zero])
  rw [C.eval,hx,C.center_tag] at e
  have zero : C.amp C.center = 0 := by
    fin_cases m <;> simpa [values,axis] using e
  exact nz (by rw [C.eqn C.center,zero,zero_smul])

theorem row_sum {a b : Fin n → V} (X : Sides a) (Y : Sides b) (k l) :
    (X.side k ∩ Y.side l).card + (X.side k ∩ Y.side (!l)).card =
      6 + (if Y.center ∈ X.side k then 1 else 0) := by
  have h := card_union_add_card_inter (X.side k ∩ Y.side l) (X.side k ∩ Y.side (!l))
  rw [← inter_union_distrib_left,Y.union,inter_univ,X.size] at h
  have e : (X.side k ∩ Y.side l) ∩ (X.side k ∩ Y.side (!l)) =
      X.side k ∩ {Y.center} := by
    ext i
    simp only [mem_inter,mem_singleton]
    constructor
    · exact fun a => ⟨a.1.1,Y.both a.1.2 a.2.2⟩
    rintro ⟨hi,rfl⟩
    exact ⟨⟨hi,Y.center_mem _⟩,hi,Y.center_mem _⟩
  rw [e] at h
  rw [← h,inter_comm (X.side k) {Y.center}]
  by_cases hc : Y.center ∈ X.side k <;> simp [hc]

theorem forced {k} (h : C.center ∈ A.side k) :
    B.center ∈ A.side k ∧ B.center ≠ C.center := by
  obtain ⟨l,hl⟩ := B.on_side C.center
  have row := A.row_sum B k l
  have h₁ := A.four B C h hl
  have box : Box d (A.side k) (B.side (!l)) := ⟨A.broad _,B.broad _⟩
  have h₂ := box.lower
  constructor
  · by_contra hn
    simp only [hn,↓reduceIte] at row
    omega
  intro e
  have hl' : C.center ∈ B.side (!l) := e ▸ B.center_mem _
  have := A.four B C h hl'
  split at row <;> omega

end Sides
end QuaternionComplexity.H
