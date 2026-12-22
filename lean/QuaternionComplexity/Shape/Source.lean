import QuaternionComplexity.Shape.Triple

/-! Reorder the four coordinate axes after selecting their four
vertices. A choice that fails to generate all the vertices can be
ruled out by a closed proper superset of them. -/
namespace QuaternionComplexity.Shape
open Imag Finset

variable {n N : ℕ} {G : Graph N} {w : Weights N} {a : Labels n}

theorem Plan.source_count (p : Plan a w G) : (univ.image p.s).card = 4 := by
  rw [card_image_of_injective,card_fin]
  intro i j h
  have hh : axis i = (axis j : W) := by rw [← p.axes,← p.axes,h]
  by_contra he
  have := congrFun hh i
  simp [axis,Ne.symm he] at this

def orders : List (List (Fin 4)) :=
  [[],[1],[2],[3],[2,1],[3,1],[1,2],[3,2],[2,3],
   [1,2,1],[3,2,1],[2,3,1],[3,1,2],[2,3,2],[1,2,3],[3,1,2,1],[2,3,2,1],[1,2,3,1],
   [2,3,1,2],[1,2,3,2],[2,3,1,2,1],[1,2,3,2,1],[1,2,3,1,2],[1,2,3,1,2,1]]

set_option maxHeartbeats 3000000 in
theorem reorder (σ : Fin 4 → Fin 4) (hi : Function.Injective σ) :
    ∃ l, ∀ i, roll l (axis (σ i)) = axis i := by
  have c : ∀ s : Fin 4 → Fin 4, (∀ i j, s i = s j → i = j) →
      orders.any (fun l => decide (∀ i, roll l (axis (s i)) = axis i)) = true := by
    decide +kernel
  obtain ⟨l,_,h⟩ := List.any_eq_true.mp (c σ (fun _ _ e => hi e))
  exact ⟨l,of_decide_eq_true h⟩

theorem roll_label {x y : W} (l) (h : label x = label y) :
    label (roll l x) = label (roll l y) := by
  obtain ⟨c,hc,rfl⟩ := same_label (.inr rfl) h
  have eq : roll l (c • y) = c • roll l y := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [roll,roll,ih]
      funext j;fin_cases i <;> fin_cases j <;> simp [R3.turn]
  rw [eq,label_smul (.inr rfl) hc]

theorem Plan.order (p : Plan a w G) (h : Admits a) {v : Fin 4 → Fin N}
    (hv : univ.image v = univ.image p.s) :
    ∃ f : Fin N → W, (∀ i, f (v i) = axis i) ∧
      (∀ e ∈ G, Gate f e) ∧ Admits (label ∘ f ∘ p.t) := by
  have hi : Function.Injective v := by
    rw [← Set.injOn_univ,← coe_univ,← card_image_iff,hv,p.source_count,card_fin]
  have hs (i) : ∃ j, p.s j = v i := by
    have : v i ∈ univ.image p.s := hv ▸ mem_image_of_mem v (mem_univ i)
    simpa using this
  choose σ e using hs
  obtain ⟨l,hl⟩ := reorder σ (fun i j eq => hi (by rw [← e,← e,eq]))
  obtain ⟨F,r,ha⟩ := h
  refine ⟨roll l ∘ p.f,?_,fun e he => (p.gates e he).roll l,_,r.roll l,?_⟩
  · intro i
    rw [Function.comp_apply,← e,p.axes,hl]
  funext i
  exact roll_label l ((p.use i).symm.trans (congrFun ha i))

def stranded (G : Graph N) (U S : Mask N) : Bool :=
  decide (U ⊆ S) && decide (S ≠ univ) &&
    G.all fun e => decide ((e \ S).card ≠ 1)

theorem Plan.generated (p : Plan a w G) (S : Mask N) :
    ¬ stranded G (univ.image p.s) S := by
  simp only [stranded,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  rintro ⟨⟨sub,ne⟩,closed⟩
  exact ne (eq_univ_of_forall (p.reach S (fun i => sub (mem_image_of_mem p.s (mem_univ i))) closed))

end QuaternionComplexity.Shape
