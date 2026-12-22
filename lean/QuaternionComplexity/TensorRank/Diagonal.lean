import QuaternionComplexity.Coordinates
import QuaternionComplexity.Projection
import QuaternionComplexity.Cross.Plane
import QuaternionComplexity.Hamilton.Ordered

/-! Lower bounds for the product of pure quaternions via diagonal restriction.
In characteristic two all four outputs are symmetric, which gives one more
constraint on the possible terms. -/
namespace QuaternionComplexity
open Submodule

variable {F : Type*} [Field F] {I J D n : ℕ} {f : Vec I F → Vec J F → Vec D F}

/-- A product of input forms, viewed as a function of a pair of vectors. -/
def Formula.term (d : Formula f n) (t : Fin n) (z : Vec I F × Vec J F) : F :=
  pairing (d.a t) z.1 * pairing (d.b t) z.2

/-- Every output is a linear combination of the products as functions of both inputs. -/
theorem Formula.output_mem_span (d : Formula f n) (k : Fin D) :
    (fun z : Vec I F × Vec J F => f z.1 z.2 k) ∈ span F (Set.range d.term) := by
  refine (mem_span_range_iff_exists_fun F).mpr ⟨fun t => d.c t k, ?_⟩
  funext z
  rw [Finset.sum_apply, ← d.eval]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- If a linear test kills `m` independent outputs, vanishing of that test
on at most `n - m` selected terms implies vanishing on every term. -/
private theorem zero_tests {V X : Type*} [AddCommGroup V] [Module F V] {m : ℕ}
    (p : V →ₗ[F] X → F) (v : Fin n → V) (u : Fin m → V)
    (hu : LinearIndependent F u) (he : ∀ i, p (u i) = 0)
    (hs : ∀ i, u i ∈ span F (Set.range v)) :
    ∃ k, k + m ≤ n ∧ ∃ a : Fin k → Fin n, ∀ x,
      (∀ i, p (v (a i)) x = 0) → ∀ j, p (v j) x = 0 := by
  obtain ⟨k, hk, a, h⟩ := compress_family p v u hu he hs
  refine ⟨k, by simpa using hk, a, fun x hx j => ?_⟩
  obtain ⟨c, hc⟩ := h (v j) (subset_span (Set.mem_range_self j))
  rw [← hc, Finset.sum_apply]
  simp [hx]

namespace Imag
private abbrev Pair (F : Type*) := Vec 3 F × Vec 3 F
private def out (k : Fin 4) (z : Pair F) : F := imagProduct z.1 z.2 k

private theorem independent : LinearIndependent F (out (F := F)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a h i
  have e (j k : Fin 3) := congrFun h ((axis j, axis k) : Pair F)
  fin_cases i
  · simpa [Finset.sum_apply, Fin.sum_univ_succ, out, imagProduct, hamilton, pureQ, axis]
      using e 0 0
  · simpa [Finset.sum_apply, Fin.sum_univ_succ, out, imagProduct, hamilton, pureQ, axis]
      using e 1 2
  · simpa [Finset.sum_apply, Fin.sum_univ_succ, out, imagProduct, hamilton, pureQ, axis]
      using e 2 0
  · simpa [Finset.sum_apply, Fin.sum_univ_succ, out, imagProduct, hamilton, pureQ, axis]
      using e 0 1

variable (d : Formula (imagProduct (F := F)) n)

/-- The three independent imaginary outputs vanish on the diagonal.
If there were at most five terms, setting two left forms to zero would
annihilate every term on a common nonzero diagonal input. -/
private theorem common_zero (hn : n ≤ 5) :
    ∃ x : Vec 3 F, x ≠ 0 ∧ ∀ t, d.term t (x, x) = 0 := by
  let diag := LinearMap.funLeft F F (fun x : Vec 3 F => (x, x))
  have zero (i : Fin 3) : diag (out i.succ) = 0 := by
    funext x
    change imagProduct x x i.succ = 0
    fin_cases i <;> simp [imagProduct, hamilton, pureQ, mul_comm]
  have hi := (independent (F := F)).comp Fin.succ (Fin.succ_injective 3)
  obtain ⟨k, hk, a, test⟩ := zero_tests diag d.term _ hi zero (fun i => d.output_mem_span i.succ)
  obtain ⟨x, hx, h⟩ := exists_perp (d.a ∘ a) (by rw [Fintype.card_fin]; omega)
  refine ⟨x, hx, test x (fun i => ?_)⟩
  exact mul_eq_zero_of_left (h i) _

/-- In characteristic two every output is symmetric. With five terms,
at most one linear condition on `y` forces each term to take equal values
at `(y,x)` and `(x,y)`. -/
private theorem symmetric_plane (h₂ : (2 : F) = 0) (hn : n ≤ 5) (x : Vec 3 F) :
    ∃ w : Vec 3 F, ∀ y, pairing w y = 0 → ∀ t, d.term t (y, x) = d.term t (x, y) := by
  let p := LinearMap.funLeft F F (fun y => (y, x)) - LinearMap.funLeft F F (fun y => (x, y))
  have sym (i : Fin 4) : p (out i) = 0 := by
    funext y
    change imagProduct y x i - imagProduct x y i = 0
    have h := commutator_eq (pureQ y) (pureQ x)
    rw [h₂, zero_smul] at h
    exact (congrFun h i).trans (by fin_cases i <;> rfl)
  obtain ⟨k, hk, a, test⟩ := zero_tests p d.term out independent sym d.output_mem_span
  let w := fun t => pairing (d.b t) x • d.a t - pairing (d.a t) x • d.b t
  refine ⟨∑ i, w (a i), fun y hy t => sub_eq_zero.mp (test y (fun i => ?_) t)⟩
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj =>
    (hj (Fin.ext (by omega))).elim)] at hy
  rw [pairing_comm, ← innerLin_apply] at hy
  simp only [w, map_sub, map_smul, innerLin_apply, smul_eq_mul, pairing_comm y] at hy
  change pairing (d.a (a i)) y * pairing (d.b (a i)) x -
    pairing (d.a (a i)) x * pairing (d.b (a i)) y = 0
  rw [mul_comm (pairing _ y)]
  exact hy

end Imag

/-- The scalar coordinate on the diagonal is the negative sum of squares. -/
theorem Formula.imagProduct_lower_of_anisotropic (d : Formula (imagProduct (F := F)) n)
    (anisotropic : ∀ x : Vec 3 F, pairing x x = 0 → x = 0) : 6 ≤ n := by
  by_contra! hn
  obtain ⟨x, hx, hz⟩ := Imag.common_zero d (by omega)
  have h := (d.eval x x 0).trans (congrArg Prod.fst (imagProduct_split x x))
  apply hx
  apply anisotropic
  apply neg_eq_zero.mp
  exact h.symm.trans (Finset.sum_eq_zero fun t _ => mul_eq_zero_of_left (hz t) _)

theorem Formula.imagProduct_lower [LinearOrder F] [IsStrictOrderedRing F]
    (d : Formula (imagProduct (F := F)) n) : 6 ≤ n :=
  d.imagProduct_lower_of_anisotropic fun _ => Ordered.pairing_self_eq_zero

/-- In characteristic two, equal values at `(y,x)` and `(x,y)` together with
vanishing at `(x,x)` force a simple product to vanish at `(y,x)`. The whole
cross product cannot vanish on a plane against a fixed nonzero `x`. -/
theorem Formula.imagProduct_lower_of_two_eq_zero (d : Formula (imagProduct (F := F)) n)
    (h₂ : (2 : F) = 0) : 6 ≤ n := by
  by_contra! hn
  obtain ⟨x, hx, hz⟩ := Imag.common_zero d (by omega)
  obtain ⟨w, hw⟩ := Imag.symmetric_plane d h₂ (by omega) x
  apply hx
  apply Cross.ker w
  intro y hy
  have e : imagProduct y x = 0 := by
    apply d.vanish
    intro t
    have ht := hw y hy t
    rcases mul_eq_zero.mp (hz t) with h|h
    · apply mul_eq_zero.mp
      exact ht.trans (mul_eq_zero_of_left h _)
    exact .inr h
  rw [← show im (imagProduct y x) = cross y x from congrArg Prod.snd (imagProduct_split y x), e]
  rfl

end QuaternionComplexity
