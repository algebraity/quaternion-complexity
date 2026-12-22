import QuaternionComplexity.Eight.Mirror

/-! Six gates leave just two unused wires. Perpendicular directions
supported on disjoint source sets and killing both helpers give tight
halves. In particular the helpers must meet every source coordinate. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset

variable {d : Decomp 8} {B : Bank d 6} {u v w h g p q : V} {i j : Fin 4}

abbrev ax (i : Fin 4) : V := basis i

@[simp] theorem ax_ax (i j) : pairing (ax i) (ax j) = if i = j then 1 else 0 :=
  pairing_axis _ _

theorem ax_self (i : Fin 4) : pairing (ax i) (ax i) = 1 := by simp

theorem ax_ne (i : Fin 4) : ax i ≠ 0 := fun e => one_ne_zero
  ((ax_self i).symm.trans (by rw [e,zero_pairing]))

theorem ax_inj : Function.Injective ax := by
  intro i j he
  by_contra hn
  have hh := ax_ax i j
  rw [he,ax_self,ite_eq_right hn] at hh
  exact one_ne_zero hh

structure Helpers8 (B : Bank d 6) (h g : V) : Prop where
  exact_set : B.nodes \ B.used = {h,g}
  ne : h ≠ g

theorem Bank.helpers8 (B : Bank d 6) : ∃ h g, Helpers8 B h g := by
  have c : (B.nodes \ B.used).card ≤ 2 := by
    have := B.eight_used rfl
    have := B.card
    rw [card_sdiff_of_subset B.subset]
    omega
  have e : (B.nodes \ B.used).card = 2 := by
    by_contra! hn
    obtain ⟨z,hz⟩ := card_le_one_iff_subset_singleton.mp
      (show (B.nodes \ B.used).card ≤ 1 by omega)
    apply B.no_helper (z := z) rfl
    intro v hv
    by_cases hi : v ∈ B.used
    · exact .inr hi
    exact .inl (mem_singleton.mp (hz (mem_sdiff.mpr ⟨hv,hi⟩)))
  obtain ⟨h,g,ne,eq⟩ := card_eq_two.mp e
  exact ⟨h,g,eq,ne⟩

namespace Helpers8

theorem swap (H : Helpers8 B h g) : Helpers8 B g h :=
  ⟨H.exact_set.trans (pair_comm _ _),H.ne.symm⟩

theorem mem (H : Helpers8 B h g) : h ∈ B.nodes ∧ h ∉ B.used :=
  mem_sdiff.mp (by rw [H.exact_set];simp)

theorem cases (H : Helpers8 B h g) (hu : u ∈ B.nodes) :
    u ∈ B.used ∨ u = h ∨ u = g := by
  by_cases hv : u ∈ B.used
  · exact .inl hv
  have he := mem_sdiff.mpr ⟨hu,hv⟩
  rw [H.exact_set,mem_insert,mem_singleton] at he
  exact .inr he

theorem halves_of (H : Helpers8 B h g)
    (np : p ≠ 0) (nq : q ≠ 0) (pq : pairing p q = 0)
    (hp : pairing h p = 0) (hq : pairing h q = 0)
    (gp : pairing g p = 0) (gq : pairing g q = 0)
    (base : ∀ i, pairing (ax i) p = 0 ∨ pairing (ax i) q = 0) :
    ∃ A, Halves d p q A := by
  have all : ∀ w ∈ B.nodes, pairing w p = 0 ∨ pairing w q = 0 := by
    refine B.closed (fun w => pairing w p = 0 ∨ pairing w q = 0) base ?_
    intro u hu v hv w hw hm iu iv
    have step {a b} (h : Mix a b w) (ha : pairing a p = 0 ∨ pairing a q = 0)
        (bp : pairing b p = 0) (bq : pairing b q = 0) :=
      ha.imp (fun e => h.pair e bp) (fun e => h.pair e bq)
    rcases H.cases hw with hw|rfl|rfl
    · rcases H.cases hu with hu|rfl|rfl
      · rcases H.cases hv with hv|rfl|rfl
        · rcases B.fresh_helper rfl hu hv hw hm with rfl|rfl
          · exact iu
          exact iv
        · exact step hm iu hp hq
        exact step hm iu gp gq
      · exact step hm.swap iv hp hq
      exact step hm.swap iv gp gq
    · exact .inl hp
    exact .inl gp
  apply halves np nq pq
  intro i
  obtain ⟨c,e⟩ := B.repr i
  rw [e,pairing_smul_left,pairing_smul_left]
  exact (all _ (B.mem i)).imp (fun e => by rw [e,mul_zero]) (fun e => by rw [e,mul_zero])

theorem hits (H : Helpers8 B h g) (i) (hi : pairing h (ax i) = 0)
    (gi : pairing g (ax i) = 0) : False := by
  obtain ⟨q,nq,perp⟩ := exists_perp ![ax i,h,g] (by decide)
  obtain ⟨A,a⟩ := H.halves_of (ax_ne i) nq (perp 0) hi (perp 1) gi (perp 2)
    (fun j => by
      by_cases e : j = i
      · subst j; exact .inr (perp 0)
      exact .inl (by simp [e]))
  have used : ax i ∈ B.used := by
    rcases H.cases (show ax i ∈ B.nodes from B.pool.axes i) with hu|he|he
    · exact hu
    · exact False.elim (pairing_self_ne (ax_ne i) (by rwa [← he] at hi))
    exact False.elim (pairing_self_ne (ax_ne i) (by rwa [← he] at gi))
  obtain ⟨t,_,ht⟩ := mem_image.mp used
  obtain ⟨c,nc,eq⟩ := B.exact_repr t
  rw [ht] at eq
  apply a.no_normal (t := t)
  · rw [a.first.mem,eq,pairing_smul_left,ax_self,mul_one]
    exact nc
  intro x hx
  rw [eq,pairing_smul_left,hx,mul_zero]

end Helpers8
end QuaternionComplexity.H
