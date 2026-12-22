import QuaternionComplexity.Slice.Sieve

/-! Extract a packed four-by-four matrix and install the forty-one
possible rows and columns of the border. -/
namespace QuaternionComplexity.Slice
open Imag

def placeRow (X i : ℕ) := row 4 X i <<< (45*i)
def expand (X : ℕ) :=
  placeRow X 0 ||| placeRow X 1 ||| placeRow X 2 ||| placeRow X 3

def prepare (P X : Trit) : Trit := ⟨P.pos ||| expand X.pos,P.neg ||| expand X.neg⟩

variable {X i j k b c : ℕ} {P T : Trit} {m : Mat} {d : K}

theorem bit_row (hj : j < 45) : Bit (placeRow X k) (45*i+j) ↔
    i = k ∧ j < 4 ∧ Bit X (4*i+j) := by
  rw [placeRow,Bit,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    row,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_shiftRight]
  constructor
  · rintro ⟨e,h,hs⟩
    have hi : i = k := by omega
    refine ⟨hi,by omega,?_⟩
    rw [show 4*k + (45*i+j-45*k) = 4*i+j by omega] at hs
    exact hs
  rintro ⟨rfl,h,hs⟩
  rw [show 45*i+j-45*i = j by omega]
  exact ⟨by omega,h,hs⟩

theorem bit_expand (hj : j < 45) :
    Bit (expand X) (45*i+j) ↔ i < 4 ∧ j < 4 ∧ Bit X (4*i+j) := by
  simp only [expand,bit_or,bit_row hj]
  have : i < 4 ↔ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rw [this]
  tauto

theorem prepare_outside (hj : j < 45) (he : 4 ≤ i ∨ 4 ≤ j) {u}
    (h : P.atVal (45*i+j) u) : (prepare P T).atVal (45*i+j) u := by
  rw [trit_at] at h ⊢
  simp only [prepare,bit_or,bit_expand hj]
  rcases he with a|a <;> simp [a.not_gt,h.1,h.2]

theorem prepare_inside (hi : i < 4) (hj : j < 4) {u}
    (h : P.atVal (45*i+j) 0) (t : T.atVal (4*i+j) u) :
    (prepare P T).atVal (45*i+j) u := by
  rw [trit_at] at h t ⊢
  simp only [prepare,bit_or,bit_expand (show j < 45 by omega),h.1,h.2,hi,hj,
    zero_ne_one,show (0 : K) ≠ -1 by decide,false_or,true_and]
  exact t

def IsPad (P : Trit) :=
  (∀ i j : Fin 4, P.atVal (45*i.val+j.val) 0) ∧
  (∀ (i : Fin 4) (b : Fin 41), P.atVal (45*i.val+(4+b.val)) (pt 4 b.val i)) ∧
  (∀ (c : Fin 41) (j : Fin 4), P.atVal (45*(4+c.val)+j.val) (pt 4 c.val j)) ∧
  (∀ b c : Fin 41, P.atVal (index b c) 0)

def Stores (T : Trit) (m : Mat) := ∀ i j, T.atVal (4*i.val+j.val) (m i j)

theorem prepare_frame (hp : IsPad P) (hb : b < 41) (hc : c < 41) (ht : Stores T m) :
    Frame (prepare P T) b c d (border m (pt 4 b) (pt 4 c) d) := by
  refine ⟨hb,hc,?_⟩
  intro i j
  cases i with
  | none =>
    cases j with
    | none =>
      simp only [atPort,border,corner,sub_self]
      exact prepare_outside (by omega) (.inl (by omega)) (hp.2.2.2 ⟨_,hb⟩ ⟨_,hc⟩)
    | some j =>
      simp only [atPort,border,corner,sub_zero]
      exact prepare_outside (by omega) (.inl (by omega)) (hp.2.2.1 ⟨_,hc⟩ j)
  | some i =>
    cases j with
    | none =>
      simp only [atPort,border,corner,sub_zero]
      exact prepare_outside (by omega) (.inr (by omega)) (hp.2.1 i ⟨_,hb⟩)
    | some j =>
      simp only [atPort,border,corner,sub_zero]
      exact prepare_inside i.isLt j.isLt (hp.1 i j) (ht i j)

end QuaternionComplexity.Slice
