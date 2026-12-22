import QuaternionComplexity.Hamilton.Symmetry

/-! Rank bounds for any rectangle of the cyclic tensor. The left
restriction is given by equations and the right by an embedding.
The set W only has to include the terms active on this rectangle. -/
namespace QuaternionComplexity.H
noncomputable section
open Finset

variable {m b n : ℕ} {U : Fin m → V} {Y : Vec b ℚ →ₗ[ℚ] V} {d : Decomp n}
    {W : Finset (Fin n)}

def Flat (U : Fin m → V) (x : V) := ∀ i, pairing (U i) x = 0

theorem Flat.cons {x u : V} : Flat (Fin.cons u U) x ↔ pairing u x = 0 ∧ Flat U x := by
  constructor
  · intro h
    exact ⟨h 0,fun i => h i.succ⟩
  rintro ⟨hu,h⟩ i
  cases i using Fin.cases with
  | zero => exact hu
  | succ i => exact h i

theorem Flat.choose (U : Fin m → V) (hm : m < 4) : ∃ x ≠ 0, Flat U x :=
  exists_perp U (by simpa)

theorem Flat.more (U : Fin m → V) (hm : m ≤ 2) (u : V) :
    ∃ x ≠ 0, Flat U x ∧ pairing u x = 0 := by
  obtain ⟨x,hx,h⟩ := Flat.choose (Fin.cons u U) (by omega)
  exact ⟨x,hx,(Flat.cons.mp h).2,(Flat.cons.mp h).1⟩

def Block (d : Decomp n) (U : Fin m → V) (Y : Vec b ℚ →ₗ[ℚ] V) (W : Finset (Fin n)) :=
  ∀ x, Flat U x → ∀ y, ∀ i ∉ W, pairing (d.a i) x = 0 ∨ pairing (d.b i) (Y y) = 0

theorem Block.eval (h : Block d U Y W) {x : V} (hx : Flat U x) (y : Vec b ℚ) (k : Fin 4) :
    ∑ i ∈ W, pairing (d.a i) x * pairing (d.b i) (Y y) * d.c i k = K x (Y y) k := by
  rw [← d.eval]
  apply sum_subset (subset_univ _)
  intro i _ hi
  rcases h x hx y i hi with e|e <;> simp [e]

theorem Block.drop (h : Block d U Y W) (i : Fin n) :
    Block d (Fin.cons (d.a i) U) Y (W.erase i) := by
  intro x hx y j hj
  obtain ⟨hi,hx⟩ := Flat.cons.mp hx
  by_cases e : j = i
  · exact .inl (by rwa [e])
  exact h x hx y j (fun hj' => hj (mem_erase.mpr ⟨e,hj'⟩))

theorem Block.slice (h : Block d U Y W) (hy : Function.Injective Y) {x : V} (hx : x ≠ 0)
    (hu : Flat U x) {R : Finset (Fin n)} (hr : ∀ i ∈ W, i ∉ R → pairing (d.a i) x = 0) :
    ∀ y, (∀ i : R, pairing (pull Y (d.b i.val)) y = 0) → y = 0 := by
  intro y hz
  apply hy
  rw [map_zero]
  apply cancel hx
  funext k
  rw [← h.eval hu]
  apply sum_eq_zero
  intro i hi
  by_cases hh : i ∈ R
  · have e := hz ⟨i,hh⟩
    simp only [pull_apply] at e
    simp [e]
  simp [hr i hi hh]

theorem Block.lower (h : Block d U Y W) (hy : Function.Injective Y) (hm : m ≤ 3) :
    b ≤ W.card := by
  obtain ⟨x,hx,hu⟩ := Flat.choose U (by omega)
  have hk := h.slice hy hx hu (R := W) (fun i hi he => (he hi).elim)
  simpa using rank_of_pairings _ hk

theorem Block.reduced (h : Block d U Y W) (hy : Function.Injective Y) (hm : m ≤ 2)
    (i : Fin n) :
    ∀ y, (∀ j : ↥(W.erase i), pairing (pull Y (d.b j.val)) y = 0) → y = 0 := by
  obtain ⟨x,hx,hu,hi⟩ := Flat.more U hm (d.a i)
  apply h.slice hy hx hu
  intro j hj he
  have : j = i := by by_contra hn; exact he (mem_erase.mpr ⟨hn,hj⟩)
  rwa [this]

theorem Block.plus_one (h : Block d U Y W) (hy : Function.Injective Y)
    (hm : m ≤ 2) (hb : 0 < b) : b+1 ≤ W.card := by
  obtain ⟨i,hi⟩ := card_pos.mp (hb.trans_le (h.lower hy (by omega)))
  have e := rank_of_pairings _ (h.reduced hy hm i)
  rw [Fintype.card_coe,card_erase_of_mem hi] at e
  omega

theorem Block.one (h : Block d U Y W) {x : V} (hx : Flat U x) {y : Vec b ℚ} (i : Fin n)
    (hz : ∀ j ∈ W, j ≠ i → pairing (d.a j) x = 0 ∨ pairing (d.b j) (Y y) = 0) :
    ∃ c : ℚ, K x (Y y) = c • d.c i := by
  by_cases hi : i ∈ W
  · refine ⟨pairing (d.a i) x * pairing (d.b i) (Y y),?_⟩
    funext k
    rw [← h.eval hx,sum_eq_single i]
    · rfl
    · intro j hj hji
      rcases hz j hj hji with e|e <;> simp [e]
    exact fun he => (he hi).elim
  refine ⟨0,?_⟩
  rw [zero_smul]
  funext k
  rw [← h.eval hx]
  apply sum_eq_zero
  intro j hj
  rcases hz j hj (fun e => hi (e ▸ hj)) with e|e <;> simp [e]

end
end QuaternionComplexity.H
