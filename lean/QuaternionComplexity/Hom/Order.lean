import QuaternionComplexity.Hom.Dictionary
import QuaternionComplexity.Hom.Walsh
import QuaternionComplexity.Imag.Charts

/-! A choice of three gate recipes either requires at least six
new linear directions or contains a forbidden Walsh triple. -/
namespace QuaternionComplexity.Hom
open Imag Finset

def axisMask := 2^0 ||| 2^1 ||| 2^3 ||| 2^9 ||| (2^27 : ℕ)
def needed (m : ℕ) := dropBits (m &&& (2^41 - 1)) axisMask

def many : ℕ → ℕ → Bool
  | 0,_ => true
  | n+1,m => (m != 0) && many n (dropBits m (2^m.log2))

def obstruction (m : ℕ) :=
  let R := needed m
  many 6 R || triples.any (fun D => D.all (fun j => R.testBit j))

def testOrder (i j k : Fin 3) :=
  (recipes i).all fun a =>
    a.testBit (41+j.val) || a.testBit (41+k.val) || (recipes j).all fun b =>
      b.testBit (41+k.val) || obstruction (a ||| b) ||
        (recipes k).all fun c => obstruction (a ||| b ||| c)

variable {A : Finset ℕ} {n m i : ℕ}

theorem axis_bit : Bit axisMask i ↔ i ∈ axes := by
  simp only [axisMask,axes,bit_or,bit_pow,mem_insert,mem_singleton]
  omega

theorem many_lower (test : many n m) (sub : ∀ j, Bit m j → j ∈ A) : n ≤ A.card := by
  induction n generalizing m A with
  | zero => omega
  | succ n ih =>
    rw [many,Bool.and_eq_true,bne_iff_ne] at test
    have le : n ≤ (A.erase m.log2).card := by
      apply ih test.2
      intro j hj
      obtain ⟨hz,hne⟩ := bit_drop.mp hj
      exact mem_erase.mpr ⟨fun e => hne (bit_pow.mpr e.symm),sub _ hz⟩
    have mem := sub _ (Nat.testBit_log2 test.1)
    rw [card_erase_of_mem mem] at le
    have := card_pos.mpr ⟨_,mem⟩
    omega

theorem obstruction_sound (h : Built A) (hc : A.card ≤ 10) (test : obstruction m)
    (sub : ∀ j < 41, Bit m j → j ∈ A) : False := by
  have bound (j) (hj : Bit (needed m) j) : j ∈ A \ axes := by
    obtain ⟨h₁,h₂⟩ := bit_drop.mp hj
    obtain ⟨h₃,h₄⟩ := bit_and.mp h₁
    exact mem_sdiff.mpr ⟨sub _ (bit_range.mp h₄) h₃,fun h => h₂ (axis_bit.mpr h)⟩
  rcases Bool.or_eq_true_iff.mp test with more|triple
  · have le := many_lower more bound
    rw [card_sdiff_of_subset h.axes_sub,show axes.card = 5 by decide] at le
    omega
  obtain ⟨D,hd,hD⟩ := List.any_eq_true.mp triple
  exact h.no_triple hc hd (fun i hi => (mem_sdiff.mp (bound _ (List.all_eq_true.mp hD _ hi))).1)

set_option maxHeartbeats 9000000 in
theorem checked_order (i j k : Fin 3) (h : i ≠ j) (e : i ≠ k) (f : j ≠ k) :
    testOrder i j k = true := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | decide +kernel

end QuaternionComplexity.Hom
