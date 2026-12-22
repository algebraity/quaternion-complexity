import QuaternionComplexity.Transpose

/-! Extract a rational decomposition from any separated program, including
programs with unused products. The pruning proof extends StudioPentarnion's
argument to allow dropping zero input forms too. -/

namespace QuaternionComplexity
open Finset
variable {I J D n m p l r o q : ℕ} {F : Type*} [Field F]

structure Formula (f : Vec I F → Vec J F → Vec D F) (n : ℕ) where
  a : Fin n → Vec I F
  b : Fin n → Vec J F
  c : Fin n → Vec D F
  eval : ∀ x y k, ∑ t, pairing (a t) x * pairing (b t) y * c t k = f x y k

variable {f : Vec I F → Vec J F → Vec D F}

theorem Formula.coeff (d : Formula f n) (i : Fin I) (j : Fin J) (k : Fin D) :
    ∑ t, d.a t i * d.b t j * d.c t k = f (axis i) (axis j) k := by
  simpa [axis, pairing, mul_ite] using d.eval (axis i) (axis j) k

def Formula.active (d : Formula f n) : Prop :=
  ∀ t, d.a t ≠ 0 ∧ d.b t ≠ 0 ∧ d.c t ≠ 0

theorem Stage.eval (s : Stage n m) (x : Vec n F) (k : Fin m) :
    s.run x k = pairing (fun j => s.run (axis j) k) x := by
  simpa [pairing, mul_comm] using s.linear x k

def Circuit.formula (s : Circuit I J D l r p o)
    (h : ∀ x y, s.run x y = f x y) : Formula f p where
  a t i := s.left.run (axis i) (s.products t).1
  b t j := s.right.run (axis j) (s.products t).2
  c t := s.expand (axis t)
  eval x y k := by
    rw [← h, Circuit.run, s.expand_linear]
    simp only [s.left.eval x, s.right.eval y]

def Supply (a : Fin n → Vec I ℚ) (l : ℕ) : Prop :=
  ∃ U, Pool l U ∧ ∀ t, Ready U (a t)

variable {f₀ : Vec I ℚ → Vec J ℚ → Vec D ℚ}

structure Stages (d : Formula f₀ n) (l r q : ℕ) : Prop where
  left : Supply d.a l
  right : Supply d.b r
  output : Supply d.c q

theorem Circuit.separated (s : Circuit I J D l r p o) (hl : s.live)
    (h : ∀ x y, s.run x y = f₀ x y) :
    ∃ q, Stages (s.formula h) l r q ∧ q + p ≤ o + D := by
  obtain ⟨a,A,ha,ea,hA⟩ := s.left.forward
  obtain ⟨b,B,hb,eb,hB⟩ := s.right.forward
  obtain ⟨q,C,hc,hC,hq⟩ := s.reversal hl
  have la : a = l := by omega
  have rb : b = r := by omega
  subst a
  subst b
  exact ⟨q,⟨⟨A,ha,fun i => Ready.of_mem (hA (s.products i).1)⟩,
    ⟨B,hb,fun i => Ready.of_mem (hB (s.products i).2)⟩,⟨C,hc,hC⟩⟩,hq⟩

/-- All three factors are nonzero after restriction, and the original
output gate count pays for the number of retained terms less D as well
as for the new direction budget q. -/
theorem Circuit.prune (s : Circuit I J D l r p o) (h : ∀ x y, s.run x y = f₀ x y) :
    ∃ n q, ∃ d : Formula f₀ n, d.active ∧ Stages d l r q ∧ n ≤ p ∧ q + n ≤ o + D := by
  classical
  obtain ⟨a,A,ha,ea,hA⟩ := s.left.forward
  obtain ⟨b,B,hb,eb,hB⟩ := s.right.forward
  obtain ⟨q,C,hc,hC,hq⟩ := s.affordable_columns
  have la : a = l := by omega
  have rb : b = r := by omega
  subst a
  subst b
  let w := s.formula h
  let T := univ.filter fun t => w.a t ≠ 0 ∧ w.b t ≠ 0 ∧ s.column t ≠ 0
  let e := T.equivFin.symm
  have he (x : Vec I ℚ) (y : Vec J ℚ) (k : Fin D) :
      ∑ t : Fin T.card, pairing (w.a (e t)) x * pairing (w.b (e t)) y * w.c (e t) k =
        f₀ x y k := by
    rw [Equiv.sum_comp e (fun t : T => pairing (w.a t) x * pairing (w.b t) y * w.c t k)]
    rw [← (Finset.attach_eq_univ : T.attach = univ), Finset.sum_attach T
      (fun t => pairing (w.a t) x * pairing (w.b t) y * w.c t k), ← w.eval]
    apply Finset.sum_subset (filter_subset _ _)
    intro t _ hn
    by_cases ha : w.a t = 0
    · simp [ha, pairing]
    by_cases hb : w.b t = 0
    · simp [hb, pairing]
    have hz : s.column t = 0 := by simpa [T,ha,hb] using hn
    have hw : w.c t = 0 := hz
    simp [hw]
  let d : Formula f₀ T.card :=
    ⟨fun t => w.a (e t),fun t => w.b (e t),fun t => w.c (e t),he⟩
  have hv : d.active := fun t => (mem_filter.mp (e t).property).2
  have hs : Stages d l r q :=
    ⟨⟨A,ha,fun t => Ready.of_mem (hA (s.products (e t)).1)⟩,
     ⟨B,hb,fun t => Ready.of_mem (hB (s.products (e t)).2)⟩,
     ⟨C,hc,fun t => hC _ (hv t).2.2⟩⟩
  have hp : T.card ≤ p := by simpa using T.card_le_univ
  have hw : T.card ≤ width s.column := by
    have hw' : width s.column = (univ.filter (fun t => s.column t ≠ 0)).card := by
      simp only [width,busy,card_filter,ne_eq,ite_not]
    rw [hw']
    exact card_le_card (fun t ht => mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp ht).2.2.2⟩)
  exact ⟨_,_,d,hv,hs,hp,by omega⟩

theorem hamilton_budget [CharZero F] {g : ℕ} (h : BilinearAt (hamilton (F := F)) p g) :
    ∃ n l r q, ∃ d : Formula (hamilton (F := ℚ)) n, d.active ∧ Stages d l r q ∧
      n ≤ p ∧ n + l + r + q ≤ g + 4 := by
  obtain ⟨l,r,o,s,eq,hs⟩ := h
  obtain ⟨n,q,d,hn,hw,hp,hc⟩ := s.prune (s.hamilton_rat hs)
  exact ⟨n,l,r,q,d,hn,hw,hp,by unfold Circuit.gates at eq; omega⟩

end QuaternionComplexity
