import QuaternionComplexity.High.Patterns

/-! Each coordinate monomial has exactly one destination in the cyclic
tensor. Every nonzero contribution to a different coordinate has to
be cancelled by a second term. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset
variable {n : ℕ} {d : Decomp n} {S T : Region} {i j k : Fin 4} {t : Fin n}

def slot (i j : Fin 4) : Fin 4 :=
  ![![0,1,2,3],![1,0,3,2],![2,3,0,1],![3,2,1,0]] i j

theorem same_row : ∀ i j k, slot i j = slot i k → j = k := by decide
theorem same_col : ∀ i j k, slot i k = slot j k → i = j := by decide

theorem slot_eq (i j k : Fin 4) : K (axis i) (axis j) k ≠ 0 ↔ k = slot i j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [K,bar,conjQ,hamilton,slot,axis]

def LiveAt (d : Decomp n) (i j : Fin 4) (t : Fin n) : Prop := d.a t i ≠ 0 ∧ d.b t j ≠ 0

theorem LiveAt.in_cells (h : LiveAt d i j t) (hi : i ∈ S) (hj : j ∈ T) :
    t ∈ cells d S T :=
  mem_inter.mpr ⟨mem_occurs.mpr ⟨_,hi,h.1⟩,mem_occurs.mpr ⟨_,hj,h.2⟩⟩

theorem slot_hit (d : Decomp n) (i j : Fin 4) : ∃ t, LiveAt d i j t ∧ d.c t (slot i j) ≠ 0 := by
  by_contra! hf
  apply (slot_eq i j (slot i j)).mpr rfl
  rw [← d.coeff]
  apply sum_eq_zero
  intro t _
  by_cases ha : d.a t i = 0
  · simp [ha]
  by_cases hb : d.b t j = 0
  · simp [hb]
  exact mul_eq_zero_of_right _ (hf t ⟨ha,hb⟩)

theorem cancel_slot (h : LiveAt d i j t) (ht : d.c t k ≠ 0) (hne : k ≠ slot i j) :
    ∃ u, u ≠ t ∧ LiveAt d i j u ∧ d.c u k ≠ 0 := by
  by_contra! hf
  have eq := d.coeff i j k
  have hk : K (axis i) (axis j) k = 0 := not_ne_iff.mp (fun e => hne ((slot_eq i j k).mp e))
  rw [hk,sum_eq_single t] at eq
  · exact (mul_ne_zero (mul_ne_zero h.1 h.2) ht) eq
  · intro u _ ne
    by_cases ha : d.a u i = 0
    · simp [ha]
    by_cases hb : d.b u j = 0
    · simp [hb]
    exact mul_eq_zero_of_right _ (hf u ne ⟨ha,hb⟩)
  simp

theorem alone (d : Decomp n) (i j : Fin 4) (h : ∀ u, LiveAt d i j u → u = t) :
    LiveAt d i j t ∧ d.c t (slot i j) ≠ 0 ∧ On {slot i j} (d.c t) := by
  obtain ⟨u,hu,hn⟩ := slot_hit d i j
  obtain rfl := h u hu
  refine ⟨hu,hn,?_⟩
  intro k hk
  by_contra he
  obtain ⟨s,hs,h',_⟩ := cancel_slot hu he (by simpa using hk)
  exact hs (h _ h')

theorem address {a : Fin n → V} {R : Finset (Fin n)} (sub : R ⊆ occurs a S)
    (ht : t ∈ R) (hp : Pure (a t)) : ∃ i ∈ S, On {i} (a t) := by
  obtain ⟨i,hi,hn⟩ := mem_occurs.mp (sub ht)
  exact ⟨i,hi,hp.same hn⟩

end QuaternionComplexity.H
