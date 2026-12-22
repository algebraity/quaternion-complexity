import QuaternionComplexity.Slice.Visit
import QuaternionComplexity.Slice.Options
import QuaternionComplexity.Slice.Budget

/-! A successful certificate rules out every product whose first
label is requested. An empty subtree can close a branch only if it
fails the simultaneous budget test. -/
namespace QuaternionComplexity.Slice
open Imag R3 Finset

structure Node where
  labels : ℕ
  loads : ℕ
  tensor : Trit
  L : Credit
  R : Credit

def root (m : ℕ) : Node := ⟨m,tally m,initial,start,start⟩

def Node.child (D : Node) (a i : ℕ) : Node :=
  ⟨D.labels - single a,D.loads - counts a,subtract D.tensor a (bOf i) (cOf i) (minusOf i),
    D.L.add (bOf i),D.R.add (cOf i)⟩

def search (n : ℕ) : ℕ → Node → Trit → ℕ → Bool
  | 0, D, _, _ => !affordable n D.L D.R
  | k+1, D, A, z =>
    if z = 0 then !affordable n D.L D.R else
      let a := z%64
      let tests := (z >>> 6) % 64
      let children := (z >>> 12) % 4096
      let T := filterMask D.tensor D.loads a tests ((z >>> 24) % 2^(22*tests)) A
      (Shape.entry D.labels a != 0) &&
        visit (fun i y => search n k (D.child a i) allOptions y)
          children (encodeMask T) (z >>> (24+22*tests))

variable {n : ℕ} {s : Scope} {S : Finset (Fin n)} {a : Fin n → Dir}
  {p : Fin n → Atom} {t : Fin n} {D : Node} {A : Trit} {k z : ℕ}

structure Real (D : Node) (s : Scope) (S : Finset (Fin n))
    (a : Fin n → Dir) (p : Fin n → Atom) : Prop where
  small : S.card < 16
  labels : D.labels = bag S a
  count : D.loads = loads S a
  terms : Matches D.tensor S a p
  costs : Permitted n s D.L D.R
  valid : ∀ i, (p i).Valid
  paid : ∀ i, (p i).fromScope s

def Pick (S : Finset (Fin n)) (a : Fin n → Dir) (p : Fin n → Atom) (A : Trit) (z : ℕ) :=
  ∀ i ∈ S, (a i).val = z%64 → ∃ j ∈ S, (a j).val = z%64 ∧ (p j).inMask A

theorem Real.child (h : Real D s S a p) (ht : t ∈ S) :
    Real (D.child (a t) (addr (p t))) s (S.erase t) a p := by
  simp only [Node.child,bOf_addr,cOf_addr,minusOf_addr]
  refine ⟨lt_of_le_of_lt (card_le_card (erase_subset _ _)) h.small,?_,?_,
    h.terms.subtract ht,h.costs.add (h.paid t),h.valid,h.paid⟩
  · simp only [h.labels,bag]
    rw [← sum_erase_add _ _ ht,Nat.add_sub_cancel]
  simp only [h.count,loads]
  rw [← sum_erase_add _ _ ht,Nat.add_sub_cancel]

theorem search_sound (hn : 9 ≤ n) (h : Real D s S a p) (hp : Pick S a p A z)
    (hs : search n k D A z) : False := by
  induction k generalizing S D A z with
  | zero => simp only [search,h.costs.test hn,Bool.not_true,Bool.false_eq_true] at hs
  | succ k ih =>
    rw [search] at hs
    split at hs
    · simp [h.costs.test hn] at hs
    rw [Bool.and_eq_true,bne_iff_ne,h.labels,h.count] at hs
    obtain ⟨i,hi,he⟩ := bag_mem h.small hs.1
    obtain ⟨j,hj,hj',hj''⟩ := hp i hi he
    have hb := h.terms.filterMask hj h.small ((z >>> 6)%64)
      ((z >>> 24) % 2^(22*((z >>> 6)%64))) hj''
    rw [hj'] at hb
    obtain ⟨y,hy⟩ := visit_complete hs.2 (encode_mem hb)
    rw [← hj'] at hy
    exact ih (h.child hj) (fun i hmem he => ⟨_,hmem,he,(h.valid i).all⟩) hy

end QuaternionComplexity.Slice
