import QuaternionComplexity.Slice.Pivot

/-! Encode a matrix in row-major order. Multiplying a single column
by a single row forms their whole outer product in parallel. There
is no carry across a row boundary. -/
namespace QuaternionComplexity.Slice
open Imag

variable {w h r c i j X Y m : ℕ} {A B : Trit} {u v : K}

def stripe (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => 2^w * stripe w h + 1

theorem scatter_bit (hw : w ≠ 0) (hr : r < h) (hc : c < w) (hy : Y < 2^w) :
    Bit ((X &&& stripe w h)*Y) (w*r+c) ↔ Bit X (w*r) ∧ Bit Y c := by
  have one := Nat.one_lt_two_pow hw
  induction h generalizing r X with
  | zero => omega
  | succ h ih =>
    let z := (X &&& stripe w (h+1)) % 2^w
    have small : z ≤ 1 := by
      unfold z
      rw [Nat.and_mod_two_pow,stripe,Nat.mul_add_mod,Nat.mod_eq_of_lt one]
      exact Nat.and_le_right
    have eq : (X &&& stripe w (h+1))*Y =
        2^w * (((X / 2^w) &&& stripe w h)*Y) + z*Y := by
      have e := Nat.div_add_mod (X &&& stripe w (h+1)) (2^w)
      change 2^w * ((X &&& stripe w (h+1)) / 2^w) + z = _ at e
      rw [Nat.and_div_two_pow,show stripe w (h+1) / 2^w = stripe w h by
        rw [stripe,Nat.mul_add_div (Nat.two_pow_pos _),Nat.div_eq_of_lt one,Nat.add_zero]] at e
      rw [← mul_assoc,← add_mul,e]
    rw [eq,Bit,Nat.testBit_two_pow_mul_add _
      ((Nat.mul_le_mul_right Y small).trans_lt (by simpa))]
    cases r with
    | zero =>
      have e : Bit z 0 ↔ Bit X 0 := by
        have hz : Bit (stripe w (h+1)) 0 := by
          rw [stripe,Bit,Nat.testBit_two_pow_mul_add _ one,ite_eq_left (Nat.pos_of_ne_zero hw)]
          rfl
        unfold z
        rw [Bit,Nat.testBit_mod_two_pow,decide_eq_true (Nat.pos_of_ne_zero hw),Bool.true_and]
        exact bit_and.trans (and_iff_left hz)
      rw [mul_zero,zero_add,ite_eq_left hc,← e]
      interval_cases z <;> simp [Bit]
    | succ r =>
      rw [Nat.mul_succ,add_right_comm,ite_eq_right (by omega),Nat.add_sub_cancel,Bit,
        Nat.testBit_add X (w*r) w]
      exact ih (r := r) (X := X / 2^w) (by omega)

def row (w X r : ℕ) := (X >>> (w*r)) % 2^w

theorem row_bit (hc : c < w) : Bit (row w X r) c ↔ Bit X (w*r+c) := by
  rw [row,Bit,Nat.testBit_mod_two_pow,decide_eq_true hc,Bool.true_and,Nat.testBit_shiftRight]
  rfl

def tile (w h X Y : ℕ) := (X &&& stripe w h) * (Y % 2^w)

theorem tile_bit (hr : r < h) (hc : c < w) :
    Bit (tile w h X Y) (w*r+c) ↔ Bit X (w*r) ∧ Bit Y c := by
  rw [tile,scatter_bit (by omega) hr hc (Nat.mod_lt _ (Nat.two_pow_pos _))]
  simp [Bit,Nat.testBit_mod_two_pow,hc]

theorem trit_at : A.atVal i u ↔ (Bit A.pos i ↔ u = 1) ∧ (Bit A.neg i ↔ u = -1) := by
  unfold Trit.atVal Bit
  apply and_congr <;> rw [Bool.eq_iff_iff,decide_eq_true_eq]

def times (w h : ℕ) (A B : Trit) : Trit :=
  ⟨tile w h A.pos B.pos ||| tile w h A.neg B.neg,
   tile w h A.pos B.neg ||| tile w h A.neg B.pos⟩

theorem times_at (hr : r < h) (hc : c < w) (ha : A.atVal (w*r) u) (hb : B.atVal c v) :
    (times w h A B).atVal (w*r+c) (u*v) := by
  rw [trit_at] at ha hb ⊢
  simp only [times,bit_or,tile_bit hr hc,ha.1,ha.2,hb.1,hb.2]
  clear ha hb
  revert u v;decide +kernel

def offset (T : Trit) (i : ℕ) := (⟨T.pos >>> i,T.neg >>> i⟩ : Trit)

theorem offset_at (h : A.atVal (i+j) u) : (offset A i).atVal j u := by
  simpa only [offset,Trit.atVal,Nat.testBit_shiftRight] using h

def negIf (b : Bool) (T : Trit) := if b then T.opp else T

theorem negIf_at (b : Bool) (h : A.atVal i u) :
    (negIf b A).atVal i (if b then -u else u) := by
  cases b
  · exact h
  exact h.opp

end QuaternionComplexity.Slice
