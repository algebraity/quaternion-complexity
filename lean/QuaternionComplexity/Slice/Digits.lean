import QuaternionComplexity.Slice.Tables

/-! Both the remaining multiplicities and all 41 active-term counts
fit in base 16. Prove absence of carries before using either field. -/
namespace QuaternionComplexity.Slice
open Shape Finset

variable {I : Type} {S : Finset I} {i j : ℕ} {f : I → ℕ}

theorem sum_div16 (S : Finset I) (g : I → ℕ) (h : ∑ t ∈ S, g t % 16 < 16) :
    (∑ t ∈ S, g t) / 16 = ∑ t ∈ S, g t / 16 := by
  have e : 16 * (∑ t ∈ S, g t / 16) + (∑ t ∈ S, g t % 16) = ∑ t ∈ S, g t := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun t _ => Nat.div_add_mod _ _
  rw [← e,Nat.mul_add_div (by decide : 0 < 16),Nat.div_eq_of_lt h,add_zero]

theorem sum_entry (hs : S.card < 16) (hf : ∀ t ∈ S, ∀ j ≤ i, entry (f t) j ≤ 1) :
    entry (∑ t ∈ S, f t) i = ∑ t ∈ S, entry (f t) i := by
  simp only [entry,Nat.shiftRight_eq_div_pow] at hf ⊢
  have small (j) (hj : j ≤ i) : ∑ t ∈ S, f t / 2^(4*j) % 16 < 16 := by
    exact lt_of_le_of_lt (sum_le_sum (fun t ht => hf t ht j hj)) (by simpa)
  have div (j) (hj : j ≤ i) : (∑ t ∈ S, f t) / 2^(4*j) = ∑ t ∈ S, f t / 2^(4*j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      simp only [Nat.mul_succ,pow_add,← Nat.div_div_eq_div_mul]
      rw [ih (by omega)]
      exact sum_div16 _ _ (small j (by omega))
  rw [div i le_rfl,sum_nat_mod,Nat.mod_eq_of_lt (small i le_rfl)]

def single (i : ℕ) := 2^(4*i)

theorem single_entry (i j) : entry (single i) j = if i = j then 1 else 0 := by
  rw [entry,single,Nat.shiftRight_eq_div_pow]
  rcases lt_trichotomy i j with h|rfl|h
  · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega)),ite_eq_right h.ne]
  · rw [Nat.div_self (by positivity),ite_eq_left rfl]
  rw [ite_eq_right h.ne',Nat.pow_div (by omega) (by decide)]
  exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show 4 ≤ 4*i-4*j by omega))

def bag (S : Finset I) (a : I → Fin 41) := ∑ t ∈ S, single (a t).val

def loads (S : Finset I) (a : I → Fin 41) := ∑ t ∈ S, counts (a t).val

def tally (m : ℕ) := ∑ j : Fin 41, entry m j.val * counts j.val

variable {a : I → Fin 41}

theorem bag_entry (hs : S.card < 16) (a : I → Fin 41) (j : ℕ) :
    entry (bag S a) j = #{t ∈ S | (a t).val = j} := by
  rw [bag,sum_entry hs (by intro t _ k _;rw [single_entry];split <;> decide)]
  simp only [single_entry,sum_boole,Nat.cast_id]

theorem bag_mem (hs : S.card < 16) (h : entry (bag S a) j ≠ 0) :
    ∃ t ∈ S, (a t).val = j := by
  rw [bag_entry hs] at h
  simpa [Finset.Nonempty] using card_pos.mp (Nat.pos_of_ne_zero h)

theorem tally_eq (hs : S.card < 16) (a : I → Fin 41) : tally (bag S a) = loads S a := by
  rw [tally,loads,← sum_fiberwise S a]
  refine sum_congr rfl fun j _ => ?_
  rw [bag_entry hs]
  simp only [Fin.val_inj]
  exact (sum_const_nat fun t ht => congrArg (fun i : Fin 41 => counts i.val) (mem_filter.mp ht).2).symm

theorem loads_entry (hs : S.card < 16) (a : I → Fin 41) (x : Fin 41) :
    entry (loads S a) x = #{t ∈ S | dot (a t) x ≠ 0} := by
  rw [loads,sum_entry hs]
  · have e (a x) : active a x = if dot a x ≠ 0 then 1 else 0 := by simp [active,ite_not]
    simp only [counts_ok,e,sum_boole,Nat.cast_id]
  intro t _ j hj
  rw [show entry (counts (a t)) j = active (a t) j from counts_ok _ ⟨_,hj.trans_lt x.isLt⟩]
  unfold active;split <;> decide

end QuaternionComplexity.Slice
