import QuaternionComplexity.Linear
import Mathlib.Algebra.Module.Pi

/-! Generalized from StudioPentarnion.DyadicTranspose. Reverse a linear output stage over the rationals. The cost argument
counts nonzero columns currently in use. It also works when equal ports
are selected, some intermediate wires are unused, two gate inputs coincide,
or contributions cancel. Free scales are finite products of allowed weights. -/
namespace QuaternionComplexity

open Finset
open scoped Classical

variable {I J D m n p o l r : ℕ}

inductive Scale : ℚ → Prop where
  | weight (w : Weight) : Scale (w.act (1 : ℚ))
  | mul {a b : ℚ} : Scale a → Scale b → Scale (a*b)

theorem Scale.one : Scale 1 := .weight .pos

theorem Scale.ne {a : ℚ} (h : Scale a) : a ≠ 0 := by
  induction h with
  | weight w => cases w <;> norm_num [Weight.act]
  | mul _ _ ha hb => exact mul_ne_zero ha hb

def basis (i : Fin D) : Vec D ℚ := fun j => if i = j then 1 else 0

/-- The value of a wire up to free scaling. -/
def Ready (S : Set (Vec D ℚ)) (x : Vec D ℚ) : Prop :=
  ∃ a : ℚ, Scale a ∧ ∃ v ∈ S, x = a • v

variable {S T : Set (Vec D ℚ)} {x y : Vec D ℚ}

theorem Ready.of_mem (h : x ∈ S) : Ready S x :=
  ⟨1, .one, x, h, (one_smul ℚ x).symm⟩

theorem Ready.mono (h : Ready S x) (inc : S ⊆ T) : Ready T x := by
  obtain ⟨a,ha,z,hz,e⟩ := h
  exact ⟨a,ha,z,inc hz,e⟩

theorem Ready.scale (h : Ready S x) {a : ℚ} (ha : Scale a) : Ready S (a • x) := by
  obtain ⟨b,hb,z,hz,rfl⟩ := h
  exact ⟨a*b,.mul ha hb,z,hz,(mul_smul a b z).symm⟩

/-- The set of rational vectors realized by a straight-line program with
D initial axes and exactly the indicated number of binary gates. -/
inductive Pool : ℕ → Set (Vec D ℚ) → Prop where
  | start : Pool 0 (Set.range basis)
  | gate {q : ℕ} {U : Set (Vec D ℚ)} {u v : Vec D ℚ} :
      Pool q U → Ready U u → Ready U v → Pool (q+1) (insert (u+v) U)

theorem Pool.axes (h : Pool n S) (i : Fin D) : basis i ∈ S := by
  induction h with
  | start => exact ⟨i, rfl⟩
  | gate _ _ _ ih => exact Set.mem_insert_of_mem _ ih

def Covered (S : Set (Vec D ℚ)) (W : Fin m → Vec D ℚ) : Prop :=
  ∀ i, W i ≠ 0 → Ready S (W i)

def busy (x : Vec D ℚ) : ℕ := if x = 0 then 0 else 1

def width (W : Fin m → Vec D ℚ) : ℕ := ∑ i, busy (W i)

def push (W : Fin m → Vec D ℚ) (j : Fin m) (x : Vec D ℚ) : Fin m → Vec D ℚ :=
  fun i => W i + if i = j then x else 0

private theorem width_push (W : Fin m → Vec D ℚ) (j : Fin m) (x : Vec D ℚ) :
    width (push W j x) + busy (W j) = width W + busy (W j + x) := by
  unfold width
  rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase univ (fun i => busy (W i)) (mem_univ j)]
  have he : ∑ i ∈ univ.erase j, busy (push W j x i) =
      ∑ i ∈ univ.erase j, busy (W i) := by
    apply sum_congr rfl
    intro i hi
    simp [push, (mem_erase.mp hi).1]
  rw [he]
  simp only [push, ite_true]
  omega

private theorem accumulate {W : Fin m → Vec D ℚ} (h : Pool n S) (hw : Covered S W)
    (hy : y ≠ 0 → Ready S y) (j : Fin m) :
    ∃ q U, Pool q U ∧ S ⊆ U ∧ Covered U (push W j y) ∧
      q + width (push W j y) ≤ n + width W + 1 := by
  have hw' := width_push W j y
  by_cases h0 : y = 0
  · subst y
    have e : push W j 0 = W := by funext i; simp [push]
    exact ⟨n,S,h,Set.Subset.rfl,e.symm ▸ hw,by rw [e]; omega⟩
  have hb : busy (W j + y) ≤ 1 := by unfold busy; split <;> omega
  by_cases hj : W j = 0
  · have : busy (W j) = 0 := by simp [busy,hj]
    refine ⟨n,S,h,Set.Subset.rfl,?_,by omega⟩
    intro i hi
    by_cases he : i = j
    · simpa [push, he, hj] using hy h0
    · simp only [push, he, ite_false, add_zero] at hi ⊢
      exact hw i hi
  · let U := insert (W j + y) S
    have inc : S ⊆ U := Set.subset_insert _ _
    refine ⟨n+1,U,h.gate (hw j hj) (hy h0),inc,?_,?_⟩
    · intro i hi
      by_cases he : i = j
      · apply Ready.of_mem
        simp [U, push, he]
      · simp only [push, he, ite_false, add_zero] at hi ⊢
        exact (hw i hi).mono inc
    · have : busy (W j) = 1 := by simp [busy, hj]
      omega

def Affordable (W : Fin m → Vec D ℚ) (b : ℕ) : Prop :=
  ∃ q U, Pool q U ∧ Covered U W ∧ q + width W ≤ b

def back (W : Fin (m+1) → Vec D ℚ) (a : Weight) (i : Fin m)
    (b : Weight) (j : Fin m) : Fin m → Vec D ℚ :=
  push (push (fun t => W t.succ) i (a.act (1 : ℚ) • W 0)) j (b.act (1 : ℚ) • W 0)

private theorem Affordable.back {W : Fin (m+1) → Vec D ℚ} {d : ℕ}
    (hw : Affordable W d) (a : Weight) (i : Fin m) (b : Weight) (j : Fin m) :
    Affordable (QuaternionComplexity.back W a i b j) (d+1) := by
  obtain ⟨q,U,h,hw,hb⟩ := hw
  let tl := fun t : Fin m => W t.succ
  have htl : Covered U tl := fun t ht => hw _ ht
  have e : width W = busy (W 0) + width tl := Fin.sum_univ_succ _
  by_cases h0 : W 0 = 0
  · have he : QuaternionComplexity.back W a i b j = tl := by
      funext t
      simp [QuaternionComplexity.back, push, h0, tl]
    rw [he]
    exact ⟨q,U,h,htl,by omega⟩
  have use : busy (W 0) = 1 := by simp [busy, h0]
  obtain ⟨q',U',p',inc,hs,h₁⟩ :=
    accumulate h htl (fun _ => (hw 0 h0).scale (.weight a)) i
  obtain ⟨q'',U'',p'',_,ht,h₂⟩ :=
    accumulate p' hs (fun _ => ((hw 0 h0).mono inc).scale (.weight b)) j
  refine ⟨q'',U'',p'',ht,?_⟩
  unfold QuaternionComplexity.back
  dsimp only [tl] at h₁ h₂ e
  omega

def Stage.pull : {m : ℕ} → Stage n m → (Fin m → Vec D ℚ) → Fin n → Vec D ℚ
  | _, .axes, W => W
  | _, .gate prev a i b j, W => Stage.pull prev (back W a i b j)

theorem Stage.affordable (s : Stage n m) (W : Fin m → Vec D ℚ) (d : ℕ)
    (h : Affordable W d) : Affordable (s.pull W) (d+m-n) := by
  induction s generalizing d with
  | axes => simpa [Stage.pull] using h
  | @gate m prev a i b j ih =>
    rw [Stage.pull, show d + (m+1) - n = (d+1) + m - n by omega]
    exact ih _ _ (h.back a i b j)

private theorem eval_push (W : Fin m → Vec D ℚ) (j : Fin m) (v : Vec D ℚ)
    (x : Fin m → ℚ) (k : Fin D) :
    ∑ i, x i * push W j v i k = ∑ i, x i * W i k + x j * v k := by
  simp [push, Pi.add_apply, ite_apply, mul_add, mul_ite, sum_add_distrib]

private theorem act_rat (w : Weight) (x : ℚ) : w.act x = x * w.act (1 : ℚ) := by
  cases w <;> norm_num [Weight.act] <;> ring

theorem Stage.pull_spec (s : Stage n m) (W : Fin m → Vec D ℚ) (x : Fin n → ℚ) (k : Fin D) :
    ∑ t, x t * s.pull W t k = ∑ t, s.run x t * W t k := by
  induction s with
  | axes => rfl
  | gate prev a i b j ih =>
    rw [Stage.pull, ih, back, eval_push, eval_push, Fin.sum_univ_succ]
    simp only [Stage.run, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul,
      act_rat a (prev.run x i), act_rat b (prev.run x j)]
    ring

def sign (b : Bool) : ℚ := if b then -1 else 1

theorem sign_scale (b : Bool) : Scale (sign b) := by
  cases b
  · exact Scale.one
  · exact Scale.weight .neg

def ports (f : Fin D → Bool × Fin m) (u : Finset (Fin D)) : Fin m → Vec D ℚ :=
  fun j k => if k ∈ u ∧ j = (f k).2 then sign (f k).1 else 0

private theorem ports_insert (f : Fin D → Bool × Fin m) (k : Fin D) (u : Finset (Fin D))
    (hk : k ∉ u) : ports f (insert k u) =
      push (ports f u) (f k).2 (sign (f k).1 • basis k) := by
  funext j a
  by_cases hka : k = a
  · subst a
    by_cases e : j = (f k).2 <;> simp [ports, push, basis, hk, e]
  · by_cases e : j = (f k).2 <;> simp [ports, push, basis, hka, Ne.symm hka, e]

private theorem affordable_ports (f : Fin D → Bool × Fin m) (u : Finset (Fin D)) :
    Affordable (ports f u) u.card := by
  induction u using Finset.induction_on with
  | empty =>
    refine ⟨0,Set.range basis,Pool.start,?_,?_⟩
    · intro i hi
      exact (hi (by funext k; simp [ports])).elim
    · have he : ports f ∅ = 0 := by funext i k; simp [ports]
      simp [he, width, busy]
  | @insert k u hk ih =>
    obtain ⟨q,U,h,hw,hwq⟩ := ih
    have hy := (Ready.of_mem (h.axes k)).scale (sign_scale (f k).1)
    obtain ⟨q',U',p',_,hs,hb⟩ := accumulate h hw (fun _ => hy) (f k).2
    rw [ports_insert f k u hk, Finset.card_insert_of_notMem hk]
    exact ⟨q',U',p',hs,by omega⟩

def Circuit.column (c : Circuit I J D l r p o) (j : Fin p) : Vec D ℚ :=
  c.expand (fun i => if j = i then (1 : ℚ) else 0)

theorem Circuit.pull_ports (c : Circuit I J D l r p o) :
    c.output.pull (QuaternionComplexity.ports c.ports univ) = c.column := by
  funext j k
  have he := c.output.pull_spec (QuaternionComplexity.ports c.ports univ)
    (fun i => if j = i then (1 : ℚ) else 0) k
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true] at he
  rw [he]
  simp only [QuaternionComplexity.ports, true_and, mem_univ, mul_ite, mul_zero, sum_ite_eq', ite_true]
  cases hh : (c.ports k).1 <;> simp [Circuit.column, Circuit.expand, sign, hh]

theorem Circuit.affordable_columns (c : Circuit I J D l r p o) : Affordable c.column (o + D) := by
  have h := affordable_ports c.ports univ
  have hh := c.output.affordable _ _ h
  rw [c.pull_ports] at hh
  rw [Finset.card_univ, Fintype.card_fin, show D + (p+o) - p = o+D by omega] at hh
  exact hh

theorem Circuit.reversal (c : Circuit I J D l r p o) (hl : c.live) :
    ∃ q U, Pool q U ∧ (∀ i, Ready U (c.column i)) ∧ q + p ≤ o + D := by
  have hh := c.affordable_columns
  obtain ⟨q,U,hq,hw,hb⟩ := hh
  have hn (i : Fin p) : c.column i ≠ 0 := by
    obtain ⟨k,hk⟩ := hl i
    exact fun e => hk (congrFun e k)
  have he : width c.column = p := by
    simp [width, busy, hn]
  exact ⟨q,U,hq,fun i => hw i (hn i),by omega⟩

theorem Stage.forward (s : Stage D m) :
    ∃ q U, Pool q U ∧ q + D = m ∧ ∀ i, (fun j => s.run (basis j) i) ∈ U := by
  induction s with
  | axes =>
    refine ⟨0,Set.range basis,Pool.start,by omega,?_⟩
    intro i
    refine ⟨i,?_⟩
    funext j
    simp [basis, Stage.run, eq_comm]
  | gate prev a i b j ih =>
    obtain ⟨q,U,hq,he,h⟩ := ih
    have ha := (Ready.of_mem (h i)).scale (Scale.weight a)
    have hb := (Ready.of_mem (h j)).scale (Scale.weight b)
    refine ⟨q+1,_,hq.gate ha hb,by omega,?_⟩
    intro t
    cases t using Fin.cases with
    | succ t =>
      apply Set.mem_insert_of_mem
      simpa only [Stage.run, Fin.cons_succ] using h t
    | zero =>
      refine Set.mem_insert_iff.mpr (Or.inl ?_)
      funext k
      simp only [Stage.run, Fin.cons_zero, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, act_rat a (prev.run (basis k) i), act_rat b (prev.run (basis k) j)]
      ring

end QuaternionComplexity
