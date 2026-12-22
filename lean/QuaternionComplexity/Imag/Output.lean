import QuaternionComplexity.Imag.Input

/-! A nonzero output slice has rank at least two. If its scalar
component is nonzero, testing on the diagonal gives rank three.
Cancelling one term then gives a bound on paired outputs. -/
noncomputable section
namespace QuaternionComplexity.Imag
open Finset

variable {n q : ℕ} {d : D n} {z : H.V} {S : Finset (Fin n)}

theorem diagonal (x : V) (z : H.V) :
    pairing (imagProduct x x) z = -(pairing x x * z 0) := by
  simp [pairing,imagProduct,pureQ,hamilton,Fin.sum_univ_succ]
  ring

theorem left_zero {x : V} (nz : z ≠ 0) (ho : pairing (im z) x = 0)
    (he : ∀ y, pairing (imagProduct x y) z = 0) : x = 0 := by
  by_contra nx
  have h := he x
  rw [diagonal,neg_eq_zero] at h
  have hz := (mul_eq_zero.mp h).resolve_left (pairing_self_ne nx)
  have ne : im z ≠ 0 := by
    intro e
    exact nz (by rw [← pure_im hz,e,map_zero])
  apply mul_ne ne nx
  have eq (i : Fin 3) : imagProduct (im z) x i.succ = pairing (imagProduct x (axis i)) z := by
    fin_cases i <;> simp [im,pairing,imagProduct,pureQ,axis,hamilton,Fin.sum_univ_succ,hz] <;> ring
  funext i
  cases i using Fin.cases with
  | zero =>
    simp [im,pairing,imagProduct,pureQ,hamilton,Fin.sum_univ_succ] at ho ⊢
    linear_combination -ho
  | succ i => exact (eq i).trans (he _)

theorem kernel (h : ∀ i ∉ S, pairing (d.c i) z = 0)
    (x : V) (hx : ∀ i : ↥S, pairing (d.a i.val) x = 0) (y : V) :
    pairing (imagProduct x y) z = 0 := by
  rw [← d.tri]
  apply sum_eq_zero
  intro i _
  by_cases hi : i ∈ S
  · rw [show pairing (d.a i) x = 0 from hx ⟨i,hi⟩,zero_mul,zero_mul]
  rw [h _ hi,mul_zero]

theorem output_rank (nz : z ≠ 0) (h : ∀ i ∉ S, pairing (d.c i) z = 0) :
    2 ≤ S.card ∧ (z 0 ≠ 0 → 3 ≤ S.card) := by
  constructor
  · let a : Option ↥S → V := fun i => i.elim (im z) (fun j => d.a j.val)
    have hh := rank_of_pairings a (fun x hx =>
      left_zero nz (hx none) (kernel h x (fun i => hx (some i))))
    rw [Fintype.card_option,Fintype.card_coe] at hh
    omega
  intro he
  suffices 3 ≤ Fintype.card ↥S by simpa
  apply rank_of_pairings (fun i : ↥S => d.a i.val)
  intro x hx
  have hh := kernel h x hx x
  rw [diagonal,neg_eq_zero] at hh
  exact pairing_self_zero _ ((mul_eq_zero.mp hh).resolve_right he)

def weight (i : Fin 4) : ℕ := if i = 0 then 3 else 2

theorem output_single (d : D n) (i : Fin 4) : weight i ≤ (seen d.c i).card := by
  have ne : (axis i : H.V) ≠ 0 := by intro e;have := congrFun e i;simp [axis] at this
  have h := output_rank (d := d) (S := seen d.c i) ne (by simp)
  by_cases hi : i = 0
  · subst i; exact h.2 (by simp [axis])
  simpa [weight,hi] using h.1

theorem output_pair' (d : D n) (i j : Fin 4) (ne : i ≠ j) (hj : j ≠ 0) :
    weight i + weight j ≤ (seen d.c i ∪ seen d.c j).card + 1 := by
  have hh := output_single d j
  rw [weight,ite_eq_right hj] at hh
  obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0 < (seen d.c j).card)
  have nt := mem_seen.mp ht
  let z := (d.c t j) • axis i - (d.c t i) • (axis j : H.V)
  have zi : z i ≠ 0 := by simpa [z,axis,ne.symm] using nt
  have nz : z ≠ 0 := fun e => zi (by rw [e];rfl)
  let S := seen d.c i ∪ seen d.c j
  have he := output_rank (d := d) (S := S.erase t) nz (by
    intro k hk
    by_cases e : k = t
    · rw [e]
      simp [z,pairing_sub_right,mul_comm]
    have ho : k ∉ S := fun ho => hk (mem_erase.mpr ⟨e,ho⟩)
    simp [S] at ho
    simp [z,pairing_sub_right,ho])
  have ht' : t ∈ S := mem_union_right _ ht
  rw [card_erase_of_mem ht'] at he
  change weight i + weight j ≤ S.card + 1
  have := card_pos.mpr (show S.Nonempty from ⟨t,ht'⟩)
  by_cases hi : i = 0
  · subst i
    have := he.2 zi
    simp only [weight,ite_eq_right hj,ite_true]
    omega
  simp only [weight,ite_eq_right hi,ite_eq_right hj]
  omega

theorem output_pair (d : D n) (i j : Fin 4) (ne : i ≠ j) :
    weight i + weight j ≤ (seen d.c i ∪ seen d.c j).card + 1 := by
  by_cases hj : j = 0
  · rw [add_comm (weight i),union_comm]
    exact output_pair' d j i ne.symm (by rwa [← hj])
  exact output_pair' d i j ne hj

end QuaternionComplexity.Imag
