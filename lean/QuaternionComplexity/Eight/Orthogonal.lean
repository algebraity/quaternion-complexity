import QuaternionComplexity.Hamilton.Transfer

/-! Polarization and the geometry of a rational orthogonal basis. -/
noncomputable section
namespace QuaternionComplexity.H

variable {p q r s x y z w : V}

theorem paired_K (x y z : V) : pairing (K x y) (K x z) = pairing x x * pairing y z := by
  rw [pairing_comm,cyclic,cyclic,undo,pairing_smul_left]

theorem K_paired (x y z : V) : pairing (K x y) (K z y) = pairing y y * pairing x z := by
  rw [pairing_comm,cyclic,undo',pairing_smul_left]

theorem K_polar (x y z w : V) :
    pairing (K x y) (K z w) + pairing (K x w) (K z y) = 2 * pairing x z * pairing y w := by
  have h := congrArg (fun v => pairing v w) (cross_undo x z y)
  simp only [pairing_add_left,pairing_smul_left] at h
  rw [cyclic (K x y),cyclic (K z y),pairing_comm (K z w)] at h
  exact h

theorem cross_undo' (p q y : V) :
    K p (K y q) + K q (K y p) = (2 * pairing p q) • y := by
  have h := undo' y (p+q)
  rw [K_add,K_add,add_K,add_K,undo',undo',pairing_add_left,pairing_add_right,
    pairing_add_right,pairing_comm q p] at h
  rw [two_mul,add_smul]
  rw [add_smul,add_smul,add_smul] at h
  apply add_left_cancel (a := pairing p p • y)
  apply add_right_cancel (b := pairing q q • y)
  rw [add_comm (K p (K y q))]
  simpa only [add_assoc] using h

structure Quad (p q r s : V) : Prop where
  np : p ≠ 0
  nq : q ≠ 0
  nr : r ≠ 0
  ns : s ≠ 0
  pq : pairing p q = 0
  pr : pairing p r = 0
  ps : pairing p s = 0
  qr : pairing q r = 0
  qs : pairing q s = 0
  rs : pairing r s = 0

theorem flip {x y : V} (h : pairing x y = 0) : pairing y x = 0 := (pairing_comm _ _).trans h

namespace Quad

theorem complete (hp : p ≠ 0) (hq : q ≠ 0) (hs : s ≠ 0)
    (e : pairing p q = 0) (f : pairing p s = 0) (g : pairing q s = 0) :
    ∃ z, Quad p q z s := by
  obtain ⟨z,hz,h⟩ := exists_perp ![p,q,s] (by decide)
  exact ⟨z,hp,hq,hz,hs,e,h 0,f,h 1,g,flip (h 2)⟩

variable (h : Quad p q r s)
include h

theorem swap : Quad q p r s :=
  ⟨h.nq,h.np,h.nr,h.ns,flip h.pq,h.qr,h.qs,h.pr,h.ps,h.rs⟩

theorem rot : Quad q r s p :=
  ⟨h.nq,h.nr,h.ns,h.np,h.qr,h.qs,flip h.pq,h.rs,flip h.pr,flip h.ps⟩

theorem span (a : pairing p x = 0) (b : pairing q x = 0) (c : pairing r x = 0) :
    ∃ k : ℚ, x = k • s := by
  obtain ⟨u,v,e⟩ := span_perp (Independent.test h.ns (flip h.rs) (pairing_self_ne h.nr))
    (Independent.test h.np h.pq (pairing_self_ne h.nq))
    (flip h.ps) (flip h.qs) (flip h.pr) (flip h.qr) a b
  rw [e,pairing_add_right,pairing_smul_right,pairing_smul_right,h.rs,mul_zero,zero_add] at c
  exact ⟨u,by rw [e,(mul_eq_zero.mp c).resolve_right (pairing_self_ne h.nr),zero_smul,add_zero]⟩

theorem mulRight (ny : y ≠ 0) : Quad (K p y) (K q y) (K r y) (K s y) := by
  refine ⟨fun e => h.np (cancel' ny e),fun e => h.nq (cancel' ny e),
    fun e => h.nr (cancel' ny e),fun e => h.ns (cancel' ny e),?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [K_paired,h.pq,h.pr,h.ps,h.qr,h.qs,h.rs,mul_zero]

end Quad
end QuaternionComplexity.H
