import QuaternionComplexity.Imag.Output

namespace QuaternionComplexity.Imag
open Finset

variable {n l r q p g : ℕ} {d : D n}

theorem output_bound (s : Supply d.c q) : (n ≤ 8 → 1 ≤ q) ∧ (n ≤ 7 → 2 ≤ q) := by
  have zero (hq : q = 0) : 9 ≤ n := by
    subst q
    have h := (sum_le_sum (s := univ) (fun i _ => output_single d i)).trans (lone_sum s)
    exact (show 9 ≤ ∑ i, weight i by decide +kernel).trans h
  have one (hq : q = 1) : 8 ≤ n := by
    subst q
    obtain ⟨i,j,h⟩ := two_lone s
    have all : ∀ i j : Fin 4, ∃ k l u v : Fin 4, k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧
        k ≠ l ∧ k ≠ u ∧ k ≠ v ∧ l ≠ u ∧ l ≠ v ∧ u ≠ v ∧
          weight k + weight l + (weight u + weight v) = 9 := by decide +kernel
    obtain ⟨k,l,u,v,ki,kj,li,lj,kl,ku,kv,lu,lv,uv,he⟩ := all i j
    have hk := h _ ki kj
    have hl := h _ li lj
    have hh := card_le_univ (seen d.c k ∪ (seen d.c l ∪ (seen d.c u ∪ seen d.c v)))
    rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hk l kl,
        disjoint_union_right.mpr ⟨hk u ku,hk v kv⟩⟩),
      card_union_of_disjoint (disjoint_union_right.mpr ⟨hl u lu,hl v lv⟩),Fintype.card_fin] at hh
    have := output_single d k
    have := output_single d l
    have := output_pair d u v uv
    omega
  omega

theorem budget {F : Type*} [Field F] [CharZero F]
    (h : BilinearAt (imagProduct (F := F)) p g) :
    ∃ n l r q, l ≤ r ∧ n ≤ p ∧ n + l + r + q ≤ g + 4 ∧ ∃ d : D n, Stages d l r q := by
  obtain ⟨l,r,o,c,hg,hc⟩ := h
  have hr : ∀ x y : V, c.run x y = imagProduct x y := by
    apply c.descend hc
    intro x y k
    fin_cases k <;> simp [imagProduct,pureQ,hamilton]
  obtain ⟨n,q,d,_,s,hn,hq⟩ := c.prune hr
  unfold Circuit.gates at hg
  rcases le_total l r with he|he
  · exact ⟨n,l,r,q,he,hn,by omega,d,s⟩
  exact ⟨n,r,l,q,he,hn,by omega,rev d,rev_stages s⟩

/-- Exact list of the remaining projective budgets that could improve a
witness. Each of these is excluded separately. -/
def Bad (n l r q : ℕ) :=
  (n = 6 ∧ ((l ≤ 3 ∧ r ≤ 3 ∧ q ≤ 4) ∨ (l ≤ 3 ∧ q ≤ 3) ∨ (l ≤ 4 ∧ q ≤ 2))) ∨
  (n = 7 ∧ l ≤ 2 ∧ ((r ≤ 2 ∧ q ≤ 3) ∨ (r ≤ 3 ∧ q ≤ 2))) ∨
  (n = 8 ∧ l ≤ 1 ∧ r ≤ 1 ∧ q ≤ 1)

theorem reduce (s : Stages d l r q) (hl : l ≤ r)
    (hn : n ≤ p) (hg : n + l + r + q ≤ g + 4) :
    Bad n l r q ∨ (6 ≤ p ∧ 13 ≤ g) ∨ (7 ≤ p ∧ 11 ≤ g) ∨
      (8 ≤ p ∧ 8 ≤ g) ∨ (9 ≤ p ∧ 5 ≤ g) := by
  have := rank d
  have := input_bound (d := d) s.left
  have := input_bound (d := rev d) s.right
  have := output_bound (d := d) s.output
  unfold Bad
  omega

end QuaternionComplexity.Imag
