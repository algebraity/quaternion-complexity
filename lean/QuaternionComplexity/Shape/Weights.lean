import QuaternionComplexity.Shape.Trace

/-! The gate lower bounds leave at most one unused vertex. After
sorting, the directional caps leave two possible multiplicity lists
at nine products and three at ten. -/
namespace QuaternionComplexity.Shape
open Imag Finset

def u9 : Weights 9 := ![1,1,1,1,1,1,1,1,1]
def d9 : Weights 9 := ![0,1,1,1,1,1,1,1,2]
def t10 : Weights 8 := ![1,1,1,1,1,1,1,3]
def u10 : Weights 8 := ![1,1,1,1,1,1,2,2]
def d10 : Weights 8 := ![0,1,1,1,1,2,2,2]

variable {N n g : ℕ} {w : Weights N} {G : Graph N} {a : Labels n}

theorem Plan.total (p : Plan a w G) : mass w univ = n := by
  rw [p.counts];exact mass_univ p.t

theorem Plan.two (p : Plan a w G) {i j} (h : i ≠ j) : w i + w j + 6 ≤ n := by
  apply le_trans _ (p.bounds {i,j})
  rw [mass,sum_pair h]
  exact Nat.add_le_add_left (mono_required ((Nat.sub_le _ _).trans (card_pair h).le)) _

theorem Plan.sorted (p : Plan a w G) (hg : G.length = g) :
    ∃ (v : Weights N) (L : Graph N), Monotone v ∧ L.length = g ∧
      (support v).card = (support w).card ∧ Nonempty (Plan a v L) := by
  refine ⟨_,_,Tuple.monotone_sort w,?_,?_,p.move (Tuple.sort w).symm (by simp)⟩
  · simp [rename,hg]
  rw [← card_map (Tuple.sort w).symm.toEmbedding (s := support w)]
  simp [support,map_filter]

set_option maxHeartbeats 800000 in
theorem lists9 {a : Labels 9} {w : Weights 9} {G : Graph 9} (p : Plan a w G)
    (h : Monotone w) : w = u9 ∨ w = d9 := by
  have t := p.total
  simp [mass,Fin.sum_univ_succ] at t
  have z := p.two (show (7 : Fin 9) ≠ 8 by decide)
  have h01 := h (show (0 : Fin 9) ≤ 1 by decide)
  have h12 := h (show (1 : Fin 9) ≤ 2 by decide)
  have h23 := h (show (2 : Fin 9) ≤ 3 by decide)
  have h34 := h (show (3 : Fin 9) ≤ 4 by decide)
  have h45 := h (show (4 : Fin 9) ≤ 5 by decide)
  have h56 := h (show (5 : Fin 9) ≤ 6 by decide)
  have h67 := h (show (6 : Fin 9) ≤ 7 by decide)
  have h78 := h (show (7 : Fin 9) ≤ 8 by decide)
  by_cases e0 : w 0 = 1
  · left
    funext i;fin_cases i <;> simp [u9] <;> omega
  right
  funext i;fin_cases i <;> simp [d9] <;> omega

set_option maxHeartbeats 800000 in
theorem lists10 {a : Labels 10} {w : Weights 8} {G : Graph 8} (p : Plan a w G)
    (h : Monotone w) (hs : 7 ≤ (support w).card) : w = t10 ∨ w = u10 ∨ w = d10 := by
  have t := p.total
  simp [mass,Fin.sum_univ_succ] at t
  have z := p.two (show (6 : Fin 8) ≠ 7 by decide)
  have h01 := h (show (0 : Fin 8) ≤ 1 by decide)
  have h12 := h (show (1 : Fin 8) ≤ 2 by decide)
  have h23 := h (show (2 : Fin 8) ≤ 3 by decide)
  have h34 := h (show (3 : Fin 8) ≤ 4 by decide)
  have h45 := h (show (4 : Fin 8) ≤ 5 by decide)
  have h56 := h (show (5 : Fin 8) ≤ 6 by decide)
  have h67 := h (show (6 : Fin 8) ≤ 7 by decide)
  have h₁ : 0 < w 1 := by
    by_contra! e
    have sub : support w ⊆ univ \ ({0,1} : Mask 8) := by
      intro i hi
      have := (mem_filter.mp hi).2
      simp only [mem_sdiff,mem_univ,true_and,mem_insert,mem_singleton]
      rintro (rfl|rfl) <;> omega
    have := hs.trans (card_le_card sub)
    rw [card_sdiff_of_subset (subset_univ _),card_pair (by decide),card_univ,Fintype.card_fin] at this
    omega
  by_cases e0 : w 7 = 3
  · left
    funext i;fin_cases i <;> simp [t10] <;> omega
  right
  by_cases e1 : w 0 = 1
  · left
    funext i;fin_cases i <;> simp [u10] <;> omega
  right
  funext i;fin_cases i <;> simp [d10] <;> omega

end QuaternionComplexity.Shape
