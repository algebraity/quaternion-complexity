import QuaternionComplexity.High.Output
import QuaternionComplexity.Eleven.Global

/-! Assemble the bounds for the ordered stage budgets. -/
namespace QuaternionComplexity.H

variable {n l r q : ℕ} {d : Decomp n}

theorem two_two_output (s : Stages d 2 2 q) (hn : n ≤ 13) : 4 ≤ q := by
  obtain ⟨A⟩ := bank (d := d) s.left
  obtain ⟨B⟩ := bank (d := cyc d) s.right
  rcases A.two_partition rfl with ⟨S,hs,a⟩|⟨S,a,b⟩ <;>
    rcases B.two_partition rfl with ⟨T,ht,c⟩|⟨T,c,e⟩
  · exact (hn.not_gt (split33 hs ht a c s.left)).elim
  · exact (hn.not_gt (split32 (d := d) hs c.size a c.split)).elim
  · exact (hn.not_gt (split23 (d := d) a.size ht a.split c)).elim
  have := a.split.count
  by_cases h : (occurs d.a S).card ≤ 6
  · exact SmallBox.row (d := d) a c e h s.output
  exact SmallBox.row (d := d) b c e (by omega) s.output

theorem one_two_output (s : Stages d 1 2 q) (hn : n ≤ 14) : 4 ≤ q := by
  obtain ⟨A⟩ := bank (d := d) s.left
  obtain ⟨B⟩ := bank (d := cyc d) s.right
  obtain ⟨S,a⟩ := A.one_partition rfl
  have := a.strip_bound (d := d)
  rcases B.two_partition rfl with ⟨T,ht,c⟩|⟨T,c,e⟩
  · have := two_three (d := d) a.size ht c
    omega
  exact SmallBox.row (d := d) a.toBand c e (by omega) s.output

theorem one_one_output (s : Stages d 1 1 q) (hn : n ≤ 15) : 2 ≤ q := by
  obtain ⟨A⟩ := bank (d := d) s.left
  obtain ⟨B⟩ := bank (d := cyc d) s.right
  obtain ⟨S,a⟩ := A.one_partition rfl
  obtain ⟨T,b⟩ := B.one_partition rfl
  have := one_one (d := d) a b
  have : 3 ≤ (cells d S T).card := (rect_pair d a.size b.size).lower
  exact SmallBox.two (d := d) ⟨a.toBand,b.toBand,by omega⟩ s.output

theorem high_bounds (s : Stages d l r q) (hl : l ≤ r) (hr : r ≤ q) :
    (n ≤ 13 → 8 ≤ l+r+q) ∧ (n ≤ 14 → 6 ≤ l+r+q) ∧ (n ≤ 15 → 4 ≤ l+r+q) := by
  have z : l = 0 → 16 ≤ n := by rintro rfl; exact zero_rank (d := d) s.left
  have o : l = 1 → 14 ≤ n := by rintro rfl; exact one_rank (d := d) s.left
  have two : l = 1 → r = 1 → 15 ≤ n := by
    rintro rfl rfl; exact two_ones (d := d) s.left s.right
  have h₂ : l = 2 → r = 2 → n ≤ 13 → 4 ≤ q := by
    rintro rfl rfl; exact two_two_output s
  have h₁ : l = 1 → r = 2 → n ≤ 14 → 4 ≤ q := by
    rintro rfl rfl; exact one_two_output s
  have h₀ : l = 1 → r = 1 → n ≤ 15 → 2 ≤ q := by
    rintro rfl rfl; exact one_one_output s
  omega

theorem global_budget (s : Stages d l r q) (hl : l ≤ r) (hr : r ≤ q) :
    32 ≤ 2*n + l + r + q := by
  have := high_bounds s hl hr
  have := low_bounds s hl hr
  have e : n = 11 → l = 3 → r = 3 → q = 3 → False := by
    rintro he rfl rfl rfl
    exact no_333 he s
  by_contra! h
  apply e <;> omega

end QuaternionComplexity.H
