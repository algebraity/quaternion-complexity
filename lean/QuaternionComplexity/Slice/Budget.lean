import QuaternionComplexity.Slice.Credit

/-! Simultaneous budget checks on the two remaining modes.
The stage budgets may be interchanged by signed coordinate changes. -/
namespace QuaternionComplexity.Slice
open Imag R3

def Supports (A : Set W) (k : ℕ) (C : Credit) :=
  ∃ i D, Account A k i D ∧ C.Correct A i D

def Permitted (n : ℕ) (s : Scope) (L R : Credit) :=
  ∃ l r, Supports s.L l L ∧ Supports s.R r R ∧
    14-n ≤ l ∧ 14-n ≤ r ∧ l+r ≤ 2*(14-n)+2

def affordable (n : ℕ) (L R : Credit) :=
  let k := 14-n
  (L.fits (k+1) && R.fits (k+1)) ||
  (L.fits k && R.fits (k+2)) ||
  (R.fits k && L.fits (k+2))

variable {n k m j : ℕ} {s : Scope} {A : Set W} {L R : Credit} {p : Atom}

theorem supports_start (h : Held A k) : Supports A k start := by
  obtain ⟨i,D,e⟩ := account h
  exact ⟨i,D,e,initial_credit e⟩

theorem Supports.add (h : Supports A k L) (hp : Present A j) :
    Supports A k (L.add j) := by
  obtain ⟨i,D,e,he⟩ := h
  exact ⟨i,D,e,he.add e hp⟩

theorem Supports.fits (h : Supports A k L) (hk : k ≤ m) (hm : m ≤ 7) : L.fits m := by
  obtain ⟨_,_,e,he⟩ := h
  exact he.fits e hk hm

theorem begin_budget (h : Shape.Paid n s) : Permitted n s start start := by
  obtain ⟨l,r,a,b,e⟩ := h
  exact ⟨l,r,supports_start a,supports_start b,e⟩

theorem Permitted.add (h : Permitted n s L R) (hp : p.fromScope s) :
    Permitted n s (L.add p.b) (R.add p.c) := by
  obtain ⟨l,r,a,b,e⟩ := h
  exact ⟨l,r,a.add hp.1,b.add hp.2,e⟩

theorem Permitted.test (h : Permitted n s L R) (hn : 9 ≤ n) : affordable n L R := by
  obtain ⟨l,r,a,b,hl,hr,ht⟩ := h
  simp only [affordable,Bool.or_eq_true,Bool.and_eq_true]
  by_cases x : 14-n+1 < l
  · exact .inr ⟨b.fits (by omega) (by omega),a.fits (by omega) (by omega)⟩
  by_cases y : 14-n+1 < r
  · exact .inl (.inr ⟨a.fits (by omega) (by omega),b.fits (by omega) (by omega)⟩)
  exact .inl (.inl ⟨a.fits (by omega) (by omega),b.fits (by omega) (by omega)⟩)

end QuaternionComplexity.Slice
