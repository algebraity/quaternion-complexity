import QuaternionComplexity.Slice.Residual

/-! Each child supplies an index and a length-delimited subtree.
Removing its bit from the mask makes the iteration exhaustive
independently of child order and independently of the claimed length. -/
namespace QuaternionComplexity.Slice
open Imag

def encodeMask (T : Trit) := T.pos ||| (T.neg <<< 2025)
def addr (p : Atom) := p.idx + if p.neg then 2025 else 0

def bOf (i : ℕ) := i%45 - 4
def cOf (i : ℕ) := i%2025 / 45 - 4
def minusOf (i : ℕ) := decide (2025 ≤ i)

variable {T : Trit} {p : Atom}

theorem encode_mem (h : p.inMask T) : Bit (encodeMask T) (addr p) := by
  apply bit_or.mpr
  unfold Atom.inMask Has at h
  cases e : p.neg
  · rw [e] at h
    left;simpa only [addr,e,Bool.false_eq_true,ite_false,add_zero] using h
  rw [e] at h
  right
  simpa only [Bit,addr,e,Nat.testBit_shiftLeft,Nat.add_sub_cancel,
    Nat.le_add_left,decide_true,Bool.true_and,ite_true] using h

@[simp] theorem bOf_addr (p : Atom) : bOf (addr p) = p.b.val := by
  unfold bOf addr Atom.idx index
  split <;> omega

@[simp] theorem cOf_addr (p : Atom) : cOf (addr p) = p.c.val := by
  unfold cOf addr Atom.idx index
  split <;> omega

@[simp] theorem minusOf_addr (p : Atom) : minusOf (addr p) = p.neg := by
  have h : p.idx < 2025 := index_lt p.b.isLt p.c.isLt
  unfold minusOf addr
  cases p.neg <;> simp [h]

def visit (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, M, _ => M == 0
  | k+1, M, z =>
    let i := z % 4096
    let n := (z >>> 12) % 2^24
    let y := z >>> 36
    f i (y % 2^n) && visit f k (dropBits M (2^i)) (y >>> n)

theorem visit_complete {k M z i : ℕ} {f} (h : visit f k M z) (hi : Bit M i) :
    ∃ y, f i y = true := by
  induction k generalizing M z with
  | zero => rw [visit,beq_iff_eq] at h;exact (hi.ne h).elim
  | succ k ih =>
    rw [visit,Bool.and_eq_true] at h
    by_cases e : z%4096 = i
    · subst i;exact ⟨_,h.1⟩
    exact ih h.2 (bit_drop.mpr ⟨hi,fun hh => e (bit_pow.mp hh)⟩)

end QuaternionComplexity.Slice
