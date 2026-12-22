import QuaternionComplexity.Imag.Probe

/-! Evaluate one probe simultaneously on all pairs of labels. A pair
of natural numbers records the positive and negative trits. The last
four positions hold the target of the same probe. -/
namespace QuaternionComplexity.Imag
open Finset

structure Trit where
  pos : ℕ
  neg : ℕ

namespace Trit

variable {X Y : Trit} {p q : Probe} {i : ℕ} {u v : K}

def atVal (A : Trit) (i : ℕ) (u : K) :=
  A.pos.testBit i = decide (u = 1) ∧ A.neg.testBit i = decide (u = -1)
instance (A : Trit) (i : ℕ) (u : K) : Decidable (A.atVal i u) := by unfold atVal;infer_instance

def plus (A B : Trit) : Trit :=
  let x := A.pos ^^^ B.pos
  let y := A.neg ^^^ B.neg
  let cancel := x &&& y
  ⟨(x ^^^ cancel) ||| (A.neg &&& B.neg), (y ^^^ cancel) ||| (A.pos &&& B.pos)⟩

def opp (A : Trit) : Trit := ⟨A.neg,A.pos⟩

def nonzero (A : Trit) := A.pos ||| A.neg

theorem atVal.add (h : X.atVal i u) (k : Y.atVal i v) : (X.plus Y).atVal i (u+v) := by
  simp only [atVal,plus,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,h.1,h.2,k.1,k.2]
  clear h k
  revert u v
  decide +kernel

theorem atVal.opp (h : X.atVal i u) : X.opp.atVal i (-u) := by
  simp only [atVal,Trit.opp,h.1,h.2]
  clear h
  revert u
  decide +kernel

theorem atVal.live (h : X.atVal i u) : Bit X.nonzero i ↔ u ≠ 0 := by
  simp only [nonzero,Bit,Nat.testBit_or,h.1,h.2]
  clear h
  revert u
  decide +kernel

def Exact (X : Trit) (p : Probe) :=
  (∀ x y : Fin 14, X.atVal (14*x.val+y.val) (pairing (outer (pt 3 x.val) (pt 3 y.val)) p)) ∧
  (∀ k : Fin 4, X.atVal (196+k.val) (target p k))

instance (X : Trit) (p : Probe) : Decidable (X.Exact p) := by unfold Exact;infer_instance

theorem target_add (p q : Probe) : target (p+q) = target p + target q := by
  funext k;fin_cases k <;> simp [target] <;> ring

theorem target_neg (p : Probe) : target (-p) = -target p := by
  funext k;fin_cases k <;> simp [target] <;> ring

theorem Exact.add (h : X.Exact p) (k : Y.Exact q) : (X.plus Y).Exact (p+q) := by
  constructor
  · intro x y
    rw [show ∀ z : Probe, pairing z (p+q) = pairing z p + pairing z q from
      fun z => (innerLin z).map_add _ _]
    exact (h.1 x y).add (k.1 x y)
  intro i
  rw [target_add]
  exact (h.2 i).add (k.2 i)

theorem Exact.opp (h : X.Exact p) : X.opp.Exact (-p) := by
  constructor
  · intro x y
    rw [show ∀ z : Probe, pairing z (-p) = -pairing z p from fun z => (innerLin z).map_neg _]
    exact (h.1 x y).opp
  intro i
  rw [target_neg]
  exact (h.2 i).opp

def empty : Trit := ⟨0,0⟩
theorem exact_empty : empty.Exact 0 := by
  constructor
  · intro x y
    rw [pairing_zero]
    exact ⟨by simp [empty],by simp [empty]⟩
  intro k
  fin_cases k <;> decide

theorem Exact.trial {n} {d : D n} (h : X.Exact p) (e : Reduced d) (t) :
    Bit X.nonzero (e.pair t) ↔ e.value t p ≠ 0 := by
  have hx : label (e.a t) ≤ 13 := (canonical (.inl rfl) _).1
  have hy : label (e.b t) ≤ 13 := (canonical (.inl rfl) _).1
  exact (h.1 ⟨_,Nat.lt_succ_of_le hx⟩ ⟨_,Nat.lt_succ_of_le hy⟩).live.trans
    (not_congr (contract _ _ _)).symm

end Trit
end QuaternionComplexity.Imag
