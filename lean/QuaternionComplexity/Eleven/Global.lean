import QuaternionComplexity.Eleven.Row
import QuaternionComplexity.Hamilton.Low

/-! The three centres would need different term indices. Two of them
must lie in the same half of the third stage, which contains only one
noncentral singleton. -/
namespace QuaternionComplexity.H
open Finset
variable {n : ℕ} {d : Decomp n}

theorem Sides.two_singles {a : Fin n → V} (A : Sides a) (k) :
    (A.side k ∩ A.atTags singles).card = 2 := by
  have e : A.side k ∩ A.atTags singles = A.atTags (ends k ∩ singles) := by
    ext; simp
  rw [e,A.count]
  cases k
  · rw [show ends false ∩ singles = {4,6} by decide]
    norm_num [A.freq_eq]
  rw [show ends true ∩ singles = {5,6} by decide]
  norm_num [A.freq_eq]

theorem Sides.distinct (A : Sides d.a) (B : Sides d.b) (C : Sides d.c) :
    B.center ≠ C.center := by
  obtain ⟨_,h⟩ := A.on_side C.center
  exact (A.forced B C h).2

theorem Sides.impossible (A : Sides d.a) (B : Sides d.b) (C : Sides d.c) : False := by
  have bc := A.distinct B C
  have ca := Sides.distinct (d := cyc d) B C A
  have ab := Sides.distinct (d := cyc (cyc d)) C A B
  have ba : Compatible B A := (Sides.compatible (d := cyc d) B C A).2
  have ca' : Compatible C A := (Sides.compatible (d := cyc (cyc d)) C A B).1
  obtain ⟨k,hc⟩ := A.on_side C.center
  have hb := (A.forced B C hc).1
  have sub : ({A.center,B.center,C.center} : Finset (Fin n)) ⊆ A.side k ∩ A.atTags singles := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact mem_inter.mpr ⟨A.center_mem _,A.mem_tags.mpr (by rw [A.center_tag]; decide)⟩
    · exact mem_inter.mpr ⟨hb,ba.center_single⟩
    exact mem_inter.mpr ⟨hc,ca'.center_single⟩
  have := card_le_card sub
  rw [A.two_singles] at this
  simp [ab,bc,ca.symm] at this

theorem no_333 (hn : n = 11) (s : Stages d 3 3 3) : False := by
  obtain ⟨A⟩ := sides (d := d) hn s.left s.right
  obtain ⟨B⟩ := sides (d := cyc d) hn s.right s.output
  obtain ⟨C⟩ := sides (d := cyc (cyc d)) hn s.output s.left
  exact A.impossible B C

end QuaternionComplexity.H

namespace QuaternionComplexity

theorem hamilton_eleven {F : Type*} [Field F] [CharZero F] {g : ℕ}
    (h : BilinearAt (hamilton (F := F)) 11 g) : 28 ≤ 11 + g := by
  by_contra! he
  obtain ⟨d,s⟩ := hamilton_eleven_reduction h he
  exact H.no_333 rfl s

end QuaternionComplexity
