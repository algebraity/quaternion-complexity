import QuaternionComplexity.Slice.Allowance

/-! Four masks of the four-gate catalog record how many distinct
labels may be absent from a catalog entry. The mask at level j
survives if the new direction is present or the old mask at j−1
was still possible. -/
namespace QuaternionComplexity.Slice
open Imag R3 Finset

structure Credit where
  seen : ℕ
  m0 : ℕ
  m1 : ℕ
  m2 : ℕ
  m3 : ℕ

def start : Credit := ⟨0,chart.all,chart.all,chart.all,chart.all⟩

def Credit.mask (R : Credit) : ℕ → ℕ
  | 0 => R.m0
  | 1 => R.m1
  | 2 => R.m2
  | _ => R.m3

def Credit.add (R : Credit) (j : ℕ) : Credit :=
  if R.seen.testBit j then R else
    let C := chart.col j
    ⟨R.seen ||| 2^j,R.m0 &&& C,(R.m1 &&& C) ||| R.m0,
      (R.m2 &&& C) ||| R.m1,(R.m3 &&& C) ||| R.m2⟩

def Credit.fits (R : Credit) (k : ℕ) :=
  (R.mask (k-4) != 0) && (decide (5 < k) || !needsSix R.seen)

variable {A : Set W} {D : Finset ℕ} {R : Credit} {k i j e : ℕ}

def Credit.Correct (R : Credit) (A : Set W) (i : ℕ) (D : Finset ℕ) :=
  Seen A R.seen ∧ ∀ e ≤ 3, #{z ∈ D | Bit R.seen z} ≤ e → Bit (R.mask e) i

theorem initial_credit (h : Account A k i D) : start.Correct A i D := by
  refine ⟨fun j hj => (bit_zero hj).elim,?_⟩
  intro e he _
  have hi : Bit chart.all i := bit_range.mpr h.2.1
  interval_cases e <;> exact hi

theorem next_mask (hj : ¬ Bit R.seen j) (he : e ≤ 3) :
    Bit ((R.add j).mask e) i ↔
      (Bit (R.mask e) i ∧ Bit (chart.col j) i) ∨ (0 < e ∧ Bit (R.mask (e-1)) i) := by
  unfold Bit at hj
  interval_cases e <;> simp [Credit.add,Credit.mask,hj]

theorem Credit.Correct.add (h : R.Correct A i D) (acc : Account A k i D) (hp : Present A j) :
    (R.add j).Correct A i D := by
  by_cases hj : Bit R.seen j
  · rw [Credit.add,ite_eq_left (show R.seen.testBit j = true from hj)];exact h
  have eq : (R.add j).seen = R.seen ||| 2^j := by rw [Credit.add,ite_eq_right (show R.seen.testBit j ≠ true from hj)]
  refine ⟨eq.symm ▸ h.1.insert hp,?_⟩
  intro e he hcard
  rw [next_mask hj he]
  rw [eq] at hcard
  rcases acc.2.2.2 j hp with hm|hm
  · have sub : {z ∈ D | Bit R.seen z} ⊆ {z ∈ D | Bit (R.seen ||| 2^j) z} := by
      intro z hz
      obtain ⟨hz,ht⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hz,bit_or.mpr (.inl ht)⟩
    exact .inl ⟨h.2 _ he ((card_le_card sub).trans hcard),hm⟩
  have sub : insert j {z ∈ D | Bit R.seen z} ⊆ {z ∈ D | Bit (R.seen ||| 2^j) z} := by
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact mem_filter.mpr ⟨hm,bit_or.mpr (.inr (bit_pow.mpr rfl))⟩
    obtain ⟨hz,ht⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,bit_or.mpr (.inl ht)⟩
  have hk := (card_le_card sub).trans hcard
  rw [card_insert_of_notMem (by simp [hj])] at hk
  exact .inr ⟨by omega,h.2 _ (by omega) (by omega)⟩

theorem Credit.Correct.fits (h : R.Correct A i D) (acc : Account A k i D)
    (hle : k ≤ e) (he : e ≤ 7) : R.fits e := by
  have hi := h.2 (e-4) (by omega)
    ((card_filter_le _ _).trans (acc.2.2.1.trans (Nat.sub_le_sub_right hle 4)))
  rw [Credit.fits,Bool.and_eq_true,bne_iff_ne,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  exact ⟨hi.ne,or_iff_not_imp_left.mpr (fun hl => h.1.five acc.1 (by omega))⟩

end QuaternionComplexity.Slice
