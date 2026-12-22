import QuaternionComplexity.Slice.Term

/-! At a search node the packed tensor is the sum of the as yet
unassigned terms. Each certificate probe selects a slice. Its
active terms give the rank bound for elimination. -/
namespace QuaternionComplexity.Slice
open Imag Finset

variable {n : ℕ} {S : Finset (Fin n)} {a : Fin n → Dir} {p : Fin n → Atom}
  {T : Trit} {t : Fin n}

def Matches (T : Trit) (S : Finset (Fin n)) (a : Fin n → Dir) (p : Fin n → Atom) :=
  ∀ (x : Dir) (i j : Fin 4),
    T.atVal (16*x.val+(4*i.val+j.val)) (∑ u ∈ S, term (a u) (p u) x i j)

def subtract (T : Trit) (a b c : ℕ) (s : Bool) := T.plus (atomTensor a b c s).opp

theorem Matches.subtract (h : Matches T S a p) (ht : t ∈ S) :
    Matches (subtract T (a t) (p t).b (p t).c (p t).neg) (S.erase t) a p := by
  intro x i j
  have e := (h x i j).add (tensor_ok (a t) (p t) x i j).opp
  rw [← sum_erase_add _ _ ht,add_neg_cancel_right] at e
  exact e

theorem thin_slice (ht : t ∈ S) {x : Dir} (ha : dot (a t) x ≠ 0)
    (hs : S.card < 16) :
    Thin (Shape.entry (loads S a) x)
      (border (fun i j => ∑ u ∈ S, term (a u) (p u) x i j)
        (pt 4 (p t).b) (pt 4 (p t).c) (coeff (a t) (p t) x)) := by
  let A := S.filter (fun u => dot (a u) x ≠ 0)
  have hm : t ∈ A := mem_filter.mpr ⟨ht,ha⟩
  have hk : Shape.entry (loads S a) x = (A.erase t).card+1 :=
    (loads_entry hs a x).trans (card_erase_add_one hm).symm
  rw [hk]
  refine border_thin _ (fun u i => coeff (a u) (p u) x * pt 4 (p u).b i)
    (fun u => pt 4 (p u).c) _ _ (coeff_ne ha _) ?_
  intro i j
  have eq : ∑ u ∈ A, term (a u) (p u) x i j = ∑ u ∈ S, term (a u) (p u) x i j := by
    refine sum_subset (filter_subset _ _) ?_
    intro u hu hn
    exact term_zero (by_contra fun he => hn (mem_filter.mpr ⟨hu,he⟩)) _ _ _
  rw [← eq,← add_sum_erase _ _ hm]
  rfl

def probe (T : Trit) (L a z : ℕ) : Trit :=
  let x := z%64
  if x < 41 ∧ (line a).nonzero.testBit (16*x) then
    negIf ((line a).neg.testBit (16*x))
      (sieve (Shape.entry L x) (prepare pad (offset T (16*x))) (z >>> 6))
  else both

theorem Atom.both (p : Atom) : p.inMask both :=
  has_same.mpr (bit_range.mpr (index_lt p.b.isLt p.c.isLt))

theorem Matches.probe (h : Matches T S a p) (ht : t ∈ S) (hs : S.card < 16) (z : ℕ) :
    (p t).inMask (probe T (loads S a) (a t) z) := by
  rw [Slice.probe]
  split
  · next hx =>
    let x : Dir := ⟨z%64,hx.1⟩
    have hn := (line_ok (a t) x).live.mp hx.2
    have eq : coeff (a t) (p t) x = sign ((p t).neg ^^ (line (a t)).neg.testBit (16*x.val)) := by
      rw [coeff,sign_mul,(line_ok (a t) x).2,mul_comm]
      congr 1
      exact (show ∀ u : K, u ≠ 0 → u = sign (decide (u = -1)) by decide) _ hn
    have hf := prepare_frame (d := coeff (a t) (p t) x) pad_ok (p t).b.isLt (p t).c.isLt
      (show Stores (offset T (16*x.val)) (fun i j => ∑ u ∈ S, term (a u) (p u) x i j) from
        fun i j => offset_at (h x i j))
    have hr := thin_slice (p := p) ht hn hs
    rw [eq] at hf hr
    exact Has.negIf (hf.sieve hr)
  exact (p t).both

def filterMask (T : Trit) (L a : ℕ) : ℕ → ℕ → Trit → Trit
  | 0, _, A => A
  | k+1, z, A => filterMask T L a k (z >>> 22) (meet A (probe T L a (z % 2^22)))

theorem Matches.filterMask (h : Matches T S a p) (ht : t ∈ S) (hs : S.card < 16)
    (k z : ℕ) {A} (hp : (p t).inMask A) :
    (p t).inMask (filterMask T (loads S a) (a t) k z A) := by
  induction k generalizing z A with
  | zero => exact hp
  | succ k ih =>
    rw [Slice.filterMask]
    exact ih _ (has_meet.mpr ⟨hp,h.probe ht hs _⟩)

end QuaternionComplexity.Slice
