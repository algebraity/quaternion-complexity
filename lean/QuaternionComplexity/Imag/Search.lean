import QuaternionComplexity.Imag.Terminal

/-! Replay a test tree from a stream of 15-bit test numbers. At an
internal node the chosen test must hit a previously unmarked label.
The recursive call checks every possible such label. -/
namespace QuaternionComplexity.Imag
open Finset

def search (c : Config) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, R, _, _, data => terminal c R 9 c.out.all data
  | k+1, P, R, X, Y, data =>
    let z := word data
    let probe := packedProbe z
    let H := probe.nonzero &&& P
    if probe.result = 0 ∨ H &&& R ≠ 0 then 0 else
    visit (fun a M cert =>
      let U := X &&& c.left.col (a/14)
      let V := Y &&& c.right.col (a%14)
      if U = 0 ∨ V = 0 then cert else
        search c k M (R ||| 2^a) U V cert) 196 H P (more data)

variable {n : ℕ} {d : D n} {e : Reduced d} {k P R X Y data i j : ℕ} {c : Config}

theorem search_sound (safe : Safe c e) (x : ∀ t, Bit (c.left.col (label (e.a t))) i)
    (y : ∀ t, Bit (c.right.col (label (e.b t))) j) (z : Fits c.out e.c)
    (hx : Bit X i) (hy : Bit Y j) (cover : e.CoversPairs P) (count : e.Chosen R k) :
    search c k P R X Y data = 0 := by
  induction k generalizing P R X Y data with
  | zero =>
    obtain ⟨i,hi,hz⟩ := z
    rw [search]
    exact terminal_sound safe count.done hz (bit_range.mpr hi)
  | succ k ih =>
    rw [search]
    dsimp only
    split
    · rfl
    next valid =>
      push Not at valid
      obtain ⟨t,ht⟩ := test_hit e valid.1
      by_contra ok
      obtain ⟨u,M,w,hu,hM,hs⟩ := visit_sound ok cover ⟨t,bit_and.mpr ⟨ht,cover t⟩⟩
      have fresh : ¬Bit R (e.pair u) :=
        fun h => (bit_and.mpr ⟨hu,h⟩).ne valid.2
      have h₁ := bit_and.mpr ⟨hx,x u⟩
      have h₂ := bit_and.mpr ⟨hy,y u⟩
      rw [e.left_label,e.right_label,ite_eq_right (not_or.mpr ⟨h₁.ne,h₂.ne⟩)] at hs
      exact hs (ih h₁ h₂ hM (count.take fresh))

def Valid (c : Config) (n : ℕ) :=
  ∀ ⦃d : D n⦄ (e : Reduced d), Fits c.left e.a → Fits c.right e.b → Fits c.out e.c → Safe c e → False

theorem certify (hn : n ≤ 9)
    (h : ∀ P ∈ charts n, ∀ i < c.left.size, ∃ X data,
      Bit X i ∧ search c n P 0 X c.right.all data ≠ 0) : Valid c n := by
  rintro d e ⟨i,hi,x⟩ ⟨j,hj,y⟩ z safe
  obtain ⟨P,hP,cover⟩ := e.chart_cover hn
  obtain ⟨X,data,hX,hs⟩ := h P hP i hi
  exact hs (search_sound safe x y z hX (bit_range.mpr hj) cover e.begin_choices)

end QuaternionComplexity.Imag
