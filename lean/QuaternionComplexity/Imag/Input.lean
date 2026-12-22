import QuaternionComplexity.Imag.Rank

/-! Coordinate incidence for stages with zero or one gate. -/
noncomputable section
namespace QuaternionComplexity.Imag
open Finset

variable {n m g : ℕ} {a : Fin n → Vec m ℚ} {d : D n} {i j : Fin m} {t : Fin n}

def seen (a : Fin n → Vec m ℚ) (i : Fin m) := univ.filter fun t => a t i ≠ 0
@[simp] theorem mem_seen : t ∈ seen a i ↔ a t i ≠ 0 := by simp [seen]

def Lone (a : Fin n → Vec m ℚ) (i : Fin m) := ∀ j, i ≠ j → Disjoint (seen a i) (seen a j)

theorem all_lone (s : Supply a 0) (i) : Lone a i := by
  obtain ⟨S,h,hs⟩ := s
  cases h
  intro j ne
  apply disjoint_left.mpr
  intro t hi hj
  obtain ⟨c,_,_,⟨k,rfl⟩,he⟩ := hs t
  by_cases e : k = i
  · exact mem_seen.mp hj (by rw [he];simp [basis,e,ne])
  exact mem_seen.mp hi (by rw [he];simp [basis,e])

theorem lone_sum (s : Supply a 0) : ∑ i, (seen a i).card ≤ n := by
  rw [← card_biUnion (s := univ) (t := seen a) (fun i _ j _ => all_lone s i j)]
  simpa using (univ.biUnion (seen a)).card_le_univ

theorem two_lone (s : Supply a 1) : ∃ i j, ∀ k, k ≠ i → k ≠ j → Lone a k := by
  obtain ⟨S,h,hs⟩ := s
  cases h with
  | @gate _ _ u v p hu hv =>
    cases p
    obtain ⟨b,_,_,⟨i,rfl⟩,rfl⟩ := hu
    obtain ⟨c,_,_,⟨j,rfl⟩,rfl⟩ := hv
    refine ⟨i,j,?_⟩
    intro k ki kj l ne
    apply disjoint_left.mpr
    intro t ht hl
    obtain ⟨r,_,x,hx,he⟩ := hs t
    rcases Set.mem_insert_iff.mp hx with rfl|⟨w,rfl⟩
    · exact mem_seen.mp ht (by rw [he];simp [basis,ki.symm,kj.symm])
    by_cases e : w = k
    · exact mem_seen.mp hl (by rw [he]; simp [basis,e,ne])
    exact mem_seen.mp ht (by rw [he];simp [basis,e])

theorem input_single (d : D n) (i : Fin 3) : 3 ≤ (seen d.a i).card := by
  apply slice d (x := axis i)
  · intro e;have := congrFun e i;simp [axis] at this
  simp

theorem input_lone {i : Fin 3} (h : Lone d.a i) : 8 ≤ n := by
  have h₁ := input_single d i
  have h₂ := pencil d (axis i) (seen d.a i)ᶜ (by
    intro x hx t ht
    rw [axis_pairing] at hx
    have hi : t ∈ seen d.a i := by simpa using ht
    apply sum_eq_zero
    intro j _
    by_cases e : i = j
    · rw [← e,hx,mul_zero]
    have ne : t ∉ seen d.a j := disjoint_left.mp (h j e) hi
    rw [show d.a t j = 0 by simpa using ne,zero_mul])
  rw [card_compl,Fintype.card_fin] at h₂
  omega

theorem input_bound (s : Supply d.a g) :
    (n ≤ 8 → 1 ≤ g) ∧ (n ≤ 7 → 2 ≤ g) ∧ (n = 6 → 3 ≤ g) := by
  have h₀ (hg : g = 0) : 9 ≤ n := by
    subst g
    have h := lone_sum s
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one] at h
    have := input_single d 0
    have := input_single d 1
    have := input_single d 2
    simp at h
    omega
  have h₁ (hg : g = 1) : 8 ≤ n := by
    subst g
    obtain ⟨i,j,h⟩ := two_lone s
    obtain ⟨k,ki,kj⟩ := (show ∀ i j : Fin 3, ∃ k, k ≠ i ∧ k ≠ j by decide) i j
    exact input_lone (h _ ki kj)
  have h₂ (hn : n = 6) := s.count (by omega) (separate d hn)
  omega

end QuaternionComplexity.Imag
