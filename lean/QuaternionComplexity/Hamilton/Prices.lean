import QuaternionComplexity.Hamilton.Counts

/-! The complete Pareto front and the minimizers of a positive
linear cost are different. The prices here are natural numbers,
so rescaling covers positive rational price ratios as well. -/
namespace QuaternionComplexity
open Witness

theorem ParetoOptimal.of_min_cost {A : ℕ → ℕ → Prop} {p g a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (h : A p g)
    (opt : ∀ m k, A m k → p*a+g*b ≤ m*a+k*b) : ParetoOptimal A p g := by
  refine ⟨h,?_⟩
  rintro m k hm ⟨mp,kg,t⟩
  apply (opt m k hm).not_gt
  rcases t with t|t
  · exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right t ha)
      (Nat.mul_le_mul_right _ kg)
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ mp)
    (Nat.mul_lt_mul_of_pos_right t hb)

/-- All optimizers, including the two ties. The first price is per
product and the second is per linear gate. -/
theorem hamilton_price_iff (F : Type*) [Field F] [CharZero F] (a b p g : ℕ)
    (ha : 0 < a) (hb : 0 < b) :
    (BilinearAt (hamilton (F := F)) p g ∧
      ∀ m k, BilinearAt (hamilton (F := F)) m k → p*a + g*b ≤ m*a + k*b) ↔
      (p = 8 ∧ g = 25 ∧ 9*b ≤ 4*a) ∨
      (p = 12 ∧ g = 16 ∧ 4*a ≤ 9*b ∧ b ≤ a) ∨
      (p = 16 ∧ g = 12 ∧ a ≤ b) := by
  constructor
  · rintro ⟨h,t⟩
    have hp := (hamilton_pareto_iff F p g).mp (ParetoOptimal.of_min_cost ha hb h t)
    have u := t _ _ (mul8_attains F)
    have v := t _ _ (mul12_attains F)
    have w := t _ _ (mul16_attains F)
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hp
    rcases hp with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
      omega
  intro price
  constructor
  · rcases price with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
    · exact mul8_attains F
    · exact mul12_attains F
    exact mul16_attains F
  intro m k h
  obtain ⟨⟨r,s⟩,mem,hr,hs⟩ := (hamilton_front F).covers m k h
  apply le_trans _ (Nat.add_le_add (Nat.mul_le_mul_right a hr) (Nat.mul_le_mul_right b hs))
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  change p*a+g*b ≤ r*a+s*b
  rcases price with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_,_⟩|⟨rfl,rfl,_⟩ <;>
    rcases mem with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
      omega

end QuaternionComplexity
