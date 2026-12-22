import QuaternionComplexity.Hom.Origin

/-! The nine quadratic parts are independent. At nine products every
quadratic product is traceless, even in a nonlinear program. -/
noncomputable section
namespace QuaternionComplexity.Hom
open Rot Finset
open scoped Classical

variable {S : Set Signal} {G P : Finset Signal} {u v w : Signal} {i : Fin 9}

def tr (u : Signal) : ℚ := ∑ j, u.2 (axis j)

theorem tr_times (u v : Signal) : tr (times u v) = pairing u.1 v.1 := by
  simp [tr,times,pairing_axis]
  rfl

theorem Shows.tr_zero (h : Shows u i) : tr u = 0 := by
  have e : tr (goal i) = 0 := by
    exact (show ∀ j, tr (goal j) = 0 by decide +kernel) i
  rcases h with rfl|rfl
  · exact e
  simpa [tr] using congrArg Neg.neg e

def CostTest (c : ℚ) (x : Vec 9 ℚ) (u : Signal) := c * tr u + pairing (score u.2) x = 0

theorem test_gate {x c a b} (h : CostTest c x u) (k : CostTest c x v) :
    CostTest c x ((a : ℚ) • u + (b : ℚ) • v) := by
  have e : tr (a • u + b • v) = a * tr u + b * tr v := by
    simp [tr,sum_add_distrib,mul_sum]
  unfold CostTest at *
  change c * tr (a • u + b • v) + pairing (score (a • u.2 + b • v.2)) x = 0
  rw [e,score_add,pairing_add_left,
    pairing_smul_left,pairing_smul_left]
  linear_combination a * h + b * k

theorem Run.linear {R : Signal → Prop} (h : Run S G P)
    (src : ∀ i, R (input i)) (mul : ∀ u ∈ P, R u)
    (add : ∀ a b : ℚ, Scale a → Scale b → ∀ u v, R u → R v → R (a • u + b • v)) :
    ∀ w ∈ S, R w := by
  induction h with
  | start =>
    rintro _ ⟨_,rfl⟩
    exact src _
  | gate _ hu hv ha hb ih =>
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl|hw
    · exact add _ _ ha hb _ _ (ih mul _ hu) (ih mul _ hv)
    exact ih mul _ hw
  | mul _ _ _ ih =>
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl|hw
    · exact mul _ (mem_insert_self _ _)
    exact ih (fun u hu => mul u (mem_insert_of_mem hu)) _ hw

theorem orth (h : Run S G P) (o : Outputs S) (c : ℚ) (x : Vec 9 ℚ)
    (hz : ∀ u ∈ P, CostTest c x u) : x = 0 := by
  have all := h.linear (R := CostTest c x)
    (fun i => by
      have e : score 0 = 0 := score_const 0
      simp [CostTest,input,tr,e])
    hz (fun _ _ _ _ _ _ => test_gate)
  funext j
  obtain ⟨u,hu,ht⟩ := o j
  obtain ⟨b,hb,he⟩ := score_target ht.target
  have h' := all u hu
  simpa [CostTest,ht.tr_zero,he,hb] using h'

theorem products (h : Run S G P) (o : Outputs S) : 9 ≤ P.card := by
  simpa using rank_of_pairings (fun u : P => score u.val.2)
    (fun x hx => orth h o 0 x (fun u hu => by simpa [CostTest] using hx ⟨u,hu⟩))

theorem traceless (h : Run S G P) (o : Outputs S) (hp : P.card ≤ 9) (hw : w ∈ P) :
    tr w = 0 := by
  let f (u : P) : Vec 10 ℚ := Fin.cons (tr u.val) (score u.val.2)
  obtain ⟨x,hx,he⟩ := exists_perp f (by simp;omega)
  have hc (u) (hu : u ∈ P) : CostTest (x 0) (fun i => x i.succ) u := by
    simpa [CostTest,pairing,f,Fin.sum_univ_succ,mul_comm] using he ⟨u,hu⟩
  have z := orth h o _ _ hc
  have t : x 0 ≠ 0 := by
    intro nz
    apply hx
    funext i
    cases i using Fin.cases with
    | zero => exact nz
    | succ i => exact congrFun z i
  simpa [CostTest,z,t] using hc _ hw

end QuaternionComplexity.Hom
