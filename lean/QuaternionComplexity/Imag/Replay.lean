import QuaternionComplexity.Imag.Orbit

/-! Replay one tree for a group of schedules. Bitwise union checks
that the groups cover the whole left catalog. -/
namespace QuaternionComplexity.Imag
open Finset

variable {c : Config} {P X n l r q i j a b u : ℕ} {R : List ℕ}

def Done (c : Config) (n P X : ℕ) :=
  ∀ i, Bit X i → ∃ Y data, Bit Y i ∧ search c n P 0 Y c.right.all data ≠ 0

def run (c : Config) (n P : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (Y,data)::tl =>
    if search c n P 0 Y c.right.all data = 0 then 0 else Y ||| run c n P tl

theorem done_run (L : List (ℕ × ℕ)) (h : run c n P L = X) : Done c n P X := by
  subst X
  induction L with
  | nil => intro i; simp [run]
  | cons x tl ih =>
    obtain ⟨Y,data⟩ := x
    intro i hi
    rw [run] at hi
    split at hi
    · exact (bit_zero hi).elim
    next ne =>
      rcases bit_or.mp hi with h|h
      · exact ⟨Y,data,h,ne⟩
      exact ih i h

theorem done_merge {Y : ℕ} (hx : Done c n P X) (hy : Done c n P Y) {Z : ℕ}
    (eq : X ||| Y = Z) : Done c n P Z := by
  subst Z
  intro i hi
  exact (bit_or.mp hi).elim (hx i) (hy i)

def Checked (c : Config) (n : ℕ) (R : List ℕ) :=
  ∀ P ∈ R, Done c n P c.left.all

theorem checked_cons (h : Done c n P c.left.all) (k : Checked c n R) :
    Checked c n (P::R) := by
  intro M hM
  rcases List.mem_cons.mp hM with rfl|h'
  · exact h
  exact k _ h'

theorem checked_nil : Checked c n [] := by simp [Checked]

theorem checked_bound
    (hn : n ≤ 9) (hr : ∀ P ∈ charts n, Representative P R)
    (h : Checked c n R)
    (le : c.left.covers 3 a) (ri : c.right.covers 3 b) (ou : c.out.covers 4 u)
    (hl : l ≤ a) (hb : r ≤ b) (hq : q ≤ u)
    (safe : ∀ {d : D n}, Stages d l r q → ∀ e : Reduced d, Safe c e)
    {d : D n} (s : Stages d l r q) : False := by
  obtain ⟨e,_,_,_⟩ := expose s le ri ou hl hb hq
  obtain ⟨P,hP,hc⟩ := e.chart_cover hn
  obtain ⟨d',s',e',M,hM,hm⟩ := (hr P hP).transport e s hc
  obtain ⟨f,⟨i,hi,x⟩,⟨j,hj,y⟩,z⟩ := expose s' le ri ou hl hb hq
  have a : f.a = e'.a := funext fun t => (f.left t).unique (e'.left t)
  have b : f.b = e'.b := funext fun t => (f.right t).unique (e'.right t)
  have w : f.c = e'.c := funext fun t => (f.out t).unique (e'.out t)
  rw [a] at x
  rw [b] at y
  rw [w] at z
  obtain ⟨Y,data,hY,hy⟩ := h M hM i (bit_range.mpr hi)
  exact hy (search_sound (safe s' e') x y z hY (bit_range.mpr hj) hm e'.begin_choices)

end QuaternionComplexity.Imag
