import QuaternionComplexity.Hom.Goal

/-! For up to four generated directions, every diagonal product
of two *distinct* orthogonal directions lies in a fixed proper
subspace of the traceless diagonals. With three directions the
same is true even if both labels coincide. -/
namespace QuaternionComplexity.Hom
open Imag Finset

def anyBits (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => f n ||| anyBits f n

theorem anyBits_in {i k m} {f : ℕ → ℕ} (hk : k < m) (h : Bit (f k) i) : Bit (anyBits f m) i := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [anyBits,bit_or]
    rcases Nat.lt_succ_iff.mp hk |>.eq_or_lt with e|e
    · subst k;exact .inl h
    exact .inr (ih e)

def forbiddenPair (C : Catalog) (self : Bool) (z : W) (i j : ℕ) :=
  if (self = true ∨ i ≠ j) ∧ pairing (pt 4 i) (pt 4 j) = 0 ∧
    pairing z (plain (pt 4 i) (pt 4 j)) ≠ 0 then C.col i &&& C.col j else 0

def blocked (C : Catalog) (self : Bool) (z : W) :=
  anyBits (fun i => anyBits (forbiddenPair C self z i) 41) 41

def failures (C : Catalog) (self : Bool) : ℕ → ℕ
  | 0 => C.all
  | n+1 => failures C self n &&& blocked C self (pt 4 (n+1))

variable {C : Catalog} {i n : ℕ} {z x y : W} {s : Bool}

theorem functions (n : ℕ) (hn : n < 13) :
    ∃ j, pairing (pt 4 (n+1)) (diag (target (corner j))) ≠ 0 :=
  (show ∀ a : Fin 13, ∃ j, pairing (pt 4 (a.val+1)) (diag (target (corner j))) ≠ 0 by
    decide +kernel) ⟨n,hn⟩

theorem blocked_bit (hx : Bit (C.col (label x)) i) (hy : Bit (C.col (label y)) i)
    (ne : s = true ∨ label x ≠ label y) (orth : pairing x y = 0)
    (nz : pairing z (plain x y) ≠ 0) : Bit (blocked C s z) i := by
  have sm4 := (show Small 4 from .inr rfl)
  obtain ⟨a,ha,ea⟩ := canon_smul sm4 x
  obtain ⟨b,hb,eb⟩ := canon_smul sm4 y
  have o : pairing (pt 4 (label x)) (pt 4 (label y)) = 0 := by
    rw [ea,eb,pairing_smul_left,pairing_smul_right] at orth
    exact (mul_eq_zero.mp ((mul_eq_zero.mp orth).resolve_left ha)).resolve_left hb
  have e : plain x y = (a*b) • plain (pt 4 (label x)) (pt 4 (label y)) := by
    calc
      _ = plain (a • pt 4 (label x)) (b • pt 4 (label y)) := congrArg₂ plain ea eb
      _ = _ := by funext j;simp [plain];ring
  have p : pairing z (plain (pt 4 (label x)) (pt 4 (label y))) ≠ 0 := by
    rw [e,pairing_smul_right] at nz
    exact right_ne_zero_of_mul nz
  apply anyBits_in (k := label x) (Nat.lt_succ_of_le (canonical sm4 x).1)
  apply anyBits_in (k := label y) (Nat.lt_succ_of_le (canonical sm4 y).1)
  unfold forbiddenPair
  split
  · exact bit_and.mpr ⟨hx,hy⟩
  next h => exact (h ⟨ne,o,p⟩).elim

theorem failures_bit (hi : i < C.size) (h : ∀ k < n, Bit (blocked C s (pt 4 (k+1))) i) :
    Bit (failures C s n) i := by
  induction n with
  | zero => exact bit_range.mpr hi
  | succ m ih => exact bit_and.mpr ⟨ih (fun k hk => h k (by omega)),h _ (by omega)⟩

theorem find_normal (hi : i < C.size) (pass : failures C s 13 = 0) :
    ∃ z : W, (∃ j, pairing z (diag (target (corner j))) ≠ 0) ∧
      ∀ x y : W, Bit (C.col (label x)) i → Bit (C.col (label y)) i →
      (s = true ∨ label x ≠ label y) → pairing x y = 0 → pairing z (plain x y) = 0 := by
  have ex : ∃ k < 13, ¬Bit (blocked C s (pt 4 (k+1))) i := by
    by_contra! hn
    exact (failures_bit hi hn).ne pass
  obtain ⟨k,hk,h⟩ := ex
  exact ⟨_,functions k hk,fun _ _ hx hy ne orth =>
    Classical.byContradiction fun nz => h (blocked_bit hx hy ne orth nz)⟩

set_option maxHeartbeats 9000000 in
theorem pass3 : failures C43 true 13 = 0 := by decide +kernel

set_option maxHeartbeats 9000000 in
theorem pass4 : failures C44 false 13 = 0 := by decide +kernel

end QuaternionComplexity.Hom
