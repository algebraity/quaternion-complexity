import QuaternionComplexity.Restriction

/-! Every decomposition of quaternion multiplication has at least eight terms
whenever the sum of four squares is anisotropic, that is, vanishes only at the
zero vector. This is the pencil argument of `Hamilton.Pencil` over an arbitrary
field with this property instead of ℚ. Every ordered field has it, so the
theorems for ordered fields are corollaries. The bound fails over ℂ, where the
tensor rank is seven. -/
namespace QuaternionComplexity
noncomputable section
open Finset

/-- The sum of `n` squares over `F` vanishes only at the zero vector. -/
def SumSqAnisotropic (F : Type*) [Field F] (n : ℕ) : Prop :=
  ∀ x : Vec n F, pairing x x = 0 → x = 0

namespace Ordered

variable {F : Type*} [Field F] {m n : ℕ}

theorem pairing_self_eq_zero [LinearOrder F] [IsStrictOrderedRing F] {x : Vec n F} (h : pairing x x = 0) : x = 0 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (f := fun i => x i * x i) (s := univ) (fun i _ => mul_self_nonneg _)).mp h
  funext i
  simpa using hz i (mem_univ i)

theorem pairing_self_ne [LinearOrder F] [IsStrictOrderedRing F] {x : Vec n F} (hx : x ≠ 0) : pairing x x ≠ 0 :=
  fun h => hx (pairing_self_eq_zero h)

/-- Over an ordered field every sum of squares is anisotropic. -/
theorem sumSqAnisotropic [LinearOrder F] [IsStrictOrderedRing F] (n : ℕ) : SumSqAnisotropic F n :=
  fun _ => pairing_self_eq_zero

theorem add_pairing (x y z : Vec n F) : pairing (x + y) z = pairing x z + pairing y z := by
  simp [pairing, add_mul, sum_add_distrib]

theorem pairing_add (x y z : Vec n F) : pairing x (y + z) = pairing x y + pairing x z :=
  (innerLin x).map_add _ _

/-- The conjugate of the product, whose trilinear form is cyclically symmetric. -/
def K (x y : Vec 4 F) : Vec 4 F := conjQ (hamilton x y)

theorem cyclic (x y z : Vec 4 F) : pairing (K x y) z = pairing (K y z) x := by
  simp [K, conjQ, hamilton, pairing, Fin.sum_univ_succ]
  ring

theorem undo (x y : Vec 4 F) : K (K x y) x = pairing x x • y := by
  funext i
  fin_cases i <;> simp [K, conjQ, hamilton, pairing, Fin.sum_univ_succ] <;> ring

theorem K_add (x y z : Vec 4 F) : K x (y + z) = K x y + K x z := by
  funext i; fin_cases i <;> simp [K, conjQ, hamilton] <;> ring

@[simp] theorem K_smul (c : F) (x y : Vec 4 F) : K x (c • y) = c • K x y := by
  funext i; fin_cases i <;> simp [K, conjQ, hamilton] <;> ring

@[simp] theorem smul_K (c : F) (x y : Vec 4 F) : K (c • x) y = c • K x y := by
  funext i; fin_cases i <;> simp [K, conjQ, hamilton] <;> ring

@[simp] theorem zero_K (x : Vec 4 F) : K 0 x = 0 := by
  simpa using smul_K (0 : F) 0 x

theorem conj_adj (x y : Vec 4 F) : pairing (conjQ x) y = pairing x (conjQ y) := by
  simp [pairing, conjQ, Fin.sum_univ_succ]

/-- A decomposition of the product gives one of `K` with the same number of terms. -/
def ofHamilton (d : Formula (hamilton (F := F)) n) : Formula (K (F := F)) n where
  a := d.a
  b := d.b
  c i := conjQ (d.c i)
  eval x y k := by
    have e := d.tri x y (conjQ (axis k))
    simp only [← conj_adj, pairing_axis] at e
    exact e

variable {d : Formula (K (F := F)) n} {U : Fin m → Vec 4 F} {W : Finset (Fin n)}

/-- The vectors on which the linear forms `U` vanish. -/
def Flat (U : Fin m → Vec 4 F) (x : Vec 4 F) : Prop := ∀ i, pairing (U i) x = 0

theorem Flat.cons {x u : Vec 4 F} : Flat (Fin.cons u U) x ↔ pairing u x = 0 ∧ Flat U x := by
  constructor
  · intro h
    exact ⟨h 0, fun i => h i.succ⟩
  rintro ⟨hu, h⟩ i
  cases i using Fin.cases with
  | zero => exact hu
  | succ i => exact h i

theorem Flat.choose (U : Fin m → Vec 4 F) (hm : m < 4) : ∃ x ≠ 0, Flat U x :=
  exists_perp U (by simpa)

theorem Flat.more (U : Fin m → Vec 4 F) (hm : m ≤ 2) (u : Vec 4 F) :
    ∃ x ≠ 0, Flat U x ∧ pairing u x = 0 := by
  obtain ⟨x, hx, h⟩ := Flat.choose (Fin.cons u U) (by omega)
  exact ⟨x, hx, (Flat.cons.mp h).2, (Flat.cons.mp h).1⟩

/-- On the first inputs where `U` vanishes, only the terms in `W` contribute. -/
def Block (d : Formula (K (F := F)) n) (U : Fin m → Vec 4 F) (W : Finset (Fin n)) : Prop :=
  ∀ x, Flat U x → ∀ y, ∀ i ∉ W, pairing (d.a i) x = 0 ∨ pairing (d.b i) y = 0

theorem Block.eval (h : Block d U W) {x : Vec 4 F} (hx : Flat U x) (y : Vec 4 F) (k : Fin 4) :
    ∑ i ∈ W, pairing (d.a i) x * pairing (d.b i) y * d.c i k = K x y k := by
  rw [← d.eval]
  apply sum_subset (subset_univ _)
  intro i _ hi
  rcases h x hx y i hi with e | e <;> simp [e]

theorem Block.drop (h : Block d U W) (i : Fin n) : Block d (Fin.cons (d.a i) U) (W.erase i) := by
  intro x hx y j hj
  obtain ⟨hi, hx⟩ := Flat.cons.mp hx
  by_cases e : j = i
  · exact .inl (by rwa [e])
  exact h x hx y j (fun hj' => hj (mem_erase.mpr ⟨e, hj'⟩))

theorem Block.one (h : Block d U W) {x : Vec 4 F} (hx : Flat U x) {y : Vec 4 F} (i : Fin n)
    (hz : ∀ j ∈ W, j ≠ i → pairing (d.a j) x = 0 ∨ pairing (d.b j) y = 0) :
    ∃ c : F, K x y = c • d.c i := by
  by_cases hi : i ∈ W
  · refine ⟨pairing (d.a i) x * pairing (d.b i) y, ?_⟩
    funext k
    rw [← h.eval hx, sum_eq_single i]
    · rfl
    · intro j hj hji
      rcases hz j hj hji with e | e <;> simp [e]
    exact fun he => (he hi).elim
  refine ⟨0, ?_⟩
  rw [zero_smul]
  funext k
  rw [← h.eval hx]
  apply sum_eq_zero
  intro j hj
  rcases hz j hj (fun e => hi (e ▸ hj)) with e | e <;> simp [e]

end Ordered

/-! The pencil argument under the sole hypothesis that the sum of four squares
is anisotropic. -/
namespace SumSqAnisotropic
open Ordered

variable {F : Type*} [Field F] {m n : ℕ}
  {d : Formula (K (F := F)) n} {U : Fin m → Vec 4 F} {W : Finset (Fin n)}

theorem pairing_self_ne (hF : SumSqAnisotropic F n) {x : Vec n F} (hx : x ≠ 0) :
    pairing x x ≠ 0 :=
  fun h => hx (hF x h)

/-- The map `y ↦ K x y` is injective for every nonzero `x`. -/
theorem cancel (hF : SumSqAnisotropic F 4) {x y : Vec 4 F} (hx : x ≠ 0) (h : K x y = 0) :
    y = 0 := by
  have e := undo x y
  rw [h, zero_K] at e
  exact (smul_eq_zero.mp e.symm).resolve_left (hF.pairing_self_ne hx)

theorem slice (hF : SumSqAnisotropic F 4) (h : Block d U W) {x : Vec 4 F} (hx : x ≠ 0)
    (hu : Flat U x) {R : Finset (Fin n)} (hr : ∀ i ∈ W, i ∉ R → pairing (d.a i) x = 0) :
    ∀ y, (∀ i : R, pairing (d.b i.val) y = 0) → y = 0 := by
  intro y hz
  apply hF.cancel hx
  funext k
  rw [← h.eval hu]
  apply sum_eq_zero
  intro i hi
  by_cases hh : i ∈ R
  · simp [hz ⟨i, hh⟩]
  simp [hr i hi hh]

theorem lower (hF : SumSqAnisotropic F 4) (h : Block d U W) (hm : m ≤ 3) : 4 ≤ W.card := by
  obtain ⟨x, hx, hu⟩ := Flat.choose U (by omega)
  have hk := hF.slice h hx hu (R := W) (fun i hi he => (he hi).elim)
  simpa using rank_of_pairings _ hk

theorem reduced (hF : SumSqAnisotropic F 4) (h : Block d U W) (hm : m ≤ 2) (i : Fin n) :
    ∀ y, (∀ j : ↥(W.erase i), pairing (d.b j.val) y = 0) → y = 0 := by
  obtain ⟨x, hx, hu, hi⟩ := Flat.more U hm (d.a i)
  apply hF.slice h hx hu
  intro j hj he
  have : j = i := by
    by_contra hn
    exact he (mem_erase.mpr ⟨hn, hj⟩)
  rwa [this]

/-- After one term with output `c` is set aside, a nonzero `w` is orthogonal to
`K c x` for a suitable `x` in the flat avoiding any given linear form. -/
theorem pencil_perp (hF : SumSqAnisotropic F 4) (U : Fin m → Vec 4 F) (c : Vec 4 F)
    (hm : m ≤ 2) :
    ∃ w ≠ 0, ∀ v : Vec 4 F, ∃ x ≠ 0, Flat U x ∧ pairing v x = 0 ∧ pairing (K c x) w = 0 := by
  obtain ⟨p, hp, ep⟩ := Flat.choose U (by omega)
  obtain ⟨q, hq, eq, hpq⟩ := Flat.more U hm p
  obtain ⟨w, hw, ew⟩ := exists_perp ![K c p, K c q] (by simp)
  have h₀ : pairing (K c p) w = 0 := by simpa using ew 0
  have h₁ : pairing (K c q) w = 0 := by simpa using ew 1
  refine ⟨w, hw, fun v => ?_⟩
  obtain ⟨a, ha, ea⟩ := exists_perp ![![pairing v p, pairing v q]] (n := 2) (by simp)
  refine ⟨a 0 • p + a 1 • q, ?_, ?_, ?_, ?_⟩
  · intro he
    have h := congrArg (pairing p) he
    simp only [pairing_add, pairing_smul_right, hpq, mul_zero, add_zero, pairing_zero] at h
    have az := (mul_eq_zero.mp h).resolve_right (hF.pairing_self_ne hp)
    rw [az, zero_smul, zero_add] at he
    have ao := (smul_eq_zero.mp he).resolve_right hq
    apply ha
    funext i
    fin_cases i
    · exact az
    exact ao
  · intro i
    simp [pairing_add, ep i, eq i]
  · rw [pairing_add, pairing_smul_right, pairing_smul_right]
    simpa [pairing, Fin.sum_univ_succ, mul_comm] using ea 0
  simp [K_add, add_pairing, h₀, h₁]

theorem pencil (hF : SumSqAnisotropic F 4) (h : Block d U W) (hm : m ≤ 2) : 6 ≤ W.card := by
  obtain ⟨i, hi⟩ := card_pos.mp (lt_of_lt_of_le (by norm_num : 0 < 4) (hF.lower h (by omega)))
  obtain ⟨w, hw, hw'⟩ := hF.pencil_perp U (d.c i) hm
  have excess : 4 < Fintype.card ↥(W.erase i) := by
    apply excess_of_single _ _ (hF.reduced h hm i) _ hw
    intro j y hy
    obtain ⟨x, hx, hu, hj, hxw⟩ := hw' (d.a j.val)
    have zeros : ∀ k ∈ W, k ≠ i → pairing (d.a k) x = 0 ∨ pairing (d.b k) y = 0 := by
      intro k hk hki
      by_cases e : k = j.val
      · exact .inl (by rwa [e])
      exact .inr (hy ⟨k, mem_erase.mpr ⟨hki, hk⟩⟩ (fun he => e (congrArg Subtype.val he)))
    obtain ⟨a, ha⟩ := h.one hu i zeros
    have hu' := congrArg (fun z => pairing z w) (undo x y)
    simp only [ha, smul_K, pairing_smul_left, hxw, mul_zero] at hu'
    rw [pairing_comm]
    exact (mul_eq_zero.mp hu'.symm).resolve_left (hF.pairing_self_ne hx)
  rw [Fintype.card_coe, card_erase_of_mem hi] at excess
  omega

theorem three (hF : SumSqAnisotropic F 4) (h : Block d U W) (hm : m ≤ 1) : 7 ≤ W.card := by
  obtain ⟨i, hi⟩ := card_pos.mp (lt_of_lt_of_le (by norm_num : 0 < 4) (hF.lower h (by omega)))
  have := hF.pencil (h.drop i) (by omega)
  rw [card_erase_of_mem hi] at this
  omega

theorem four (hF : SumSqAnisotropic F 4) (h : Block d U W) (hm : m = 0) : 8 ≤ W.card := by
  obtain ⟨i, hi⟩ := card_pos.mp (lt_of_lt_of_le (by norm_num : 0 < 4) (hF.lower h (by omega)))
  have := hF.three (h.drop i) (by omega)
  rw [card_erase_of_mem hi] at this
  omega

theorem rank (hF : SumSqAnisotropic F 4) (d : Formula (K (F := F)) n) : 8 ≤ n := by
  have h : Block d ![] univ := fun _ _ _ i hi => False.elim (hi (mem_univ i))
  simpa using hF.four h rfl

/-- If the sum of four squares vanishes only at zero, then every decomposition
of quaternion multiplication has at least eight terms. -/
theorem hamilton_rank (hF : SumSqAnisotropic F 4) (d : Formula (hamilton (F := F)) n) :
    8 ≤ n :=
  hF.rank (ofHamilton d)

end SumSqAnisotropic

/-! The same statements over an ordered field. -/
namespace Ordered

variable {F : Type*} [Field F] {m n : ℕ}
  {d : Formula (K (F := F)) n} {U : Fin m → Vec 4 F} {W : Finset (Fin n)}

theorem cancel [LinearOrder F] [IsStrictOrderedRing F] {x y : Vec 4 F} (hx : x ≠ 0) (h : K x y = 0) : y = 0 :=
  (sumSqAnisotropic 4).cancel hx h

theorem Block.slice [LinearOrder F] [IsStrictOrderedRing F] (h : Block d U W) {x : Vec 4 F} (hx : x ≠ 0) (hu : Flat U x)
    {R : Finset (Fin n)} (hr : ∀ i ∈ W, i ∉ R → pairing (d.a i) x = 0) :
    ∀ y, (∀ i : R, pairing (d.b i.val) y = 0) → y = 0 :=
  (sumSqAnisotropic 4).slice h hx hu hr

theorem Block.lower [LinearOrder F] [IsStrictOrderedRing F] (h : Block d U W) (hm : m ≤ 3) : 4 ≤ W.card :=
  (sumSqAnisotropic 4).lower h hm

theorem Block.reduced [LinearOrder F] [IsStrictOrderedRing F] (h : Block d U W) (hm : m ≤ 2) (i : Fin n) :
    ∀ y, (∀ j : ↥(W.erase i), pairing (d.b j.val) y = 0) → y = 0 :=
  (sumSqAnisotropic 4).reduced h hm i

/-- After one term with output `c` is set aside, a nonzero `w` is orthogonal to
`K c x` for a suitable `x` in the flat avoiding any given linear form. -/
theorem pencil_perp [LinearOrder F] [IsStrictOrderedRing F] (U : Fin m → Vec 4 F) (c : Vec 4 F) (hm : m ≤ 2) :
    ∃ w ≠ 0, ∀ v : Vec 4 F, ∃ x ≠ 0, Flat U x ∧ pairing v x = 0 ∧ pairing (K c x) w = 0 :=
  (sumSqAnisotropic 4).pencil_perp U c hm

theorem Block.pencil [LinearOrder F] [IsStrictOrderedRing F] (h : Block d U W) (hm : m ≤ 2) : 6 ≤ W.card :=
  (sumSqAnisotropic 4).pencil h hm

theorem Block.three [LinearOrder F] [IsStrictOrderedRing F] (h : Block d U W) (hm : m ≤ 1) : 7 ≤ W.card :=
  (sumSqAnisotropic 4).three h hm

theorem Block.four [LinearOrder F] [IsStrictOrderedRing F] (h : Block d U W) (hm : m = 0) : 8 ≤ W.card :=
  (sumSqAnisotropic 4).four h hm

theorem rank [LinearOrder F] [IsStrictOrderedRing F] (d : Formula (K (F := F)) n) : 8 ≤ n :=
  (sumSqAnisotropic 4).rank d

/-- Every decomposition of quaternion multiplication over an ordered field
has at least eight terms. -/
theorem hamilton_rank [LinearOrder F] [IsStrictOrderedRing F] (d : Formula (hamilton (F := F)) n) : 8 ≤ n :=
  rank (ofHamilton d)

end Ordered
end
end QuaternionComplexity
