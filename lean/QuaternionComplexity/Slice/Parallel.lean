import QuaternionComplexity.Slice.Scatter

/-! The 45-by-45 array stores all choices of the two borders. Rows
and columns zero through three contain the common matrix. Each other
row or column is indexed by one of the 41 projective labels, including
the zero vector. The prescribed corner scalar is kept separately. -/
namespace QuaternionComplexity.Slice
open Imag

def atPort (a : ℕ) : Idx → ℕ
  | some j => j.val
  | none => 4+a

def corner (d : K) : Idx → Idx → K
  | none, none => d
  | _, _ => 0

def index (b c : ℕ) := 45*(4+c)+(4+b)

structure Frame (T : Trit) (b c : ℕ) (d : K) (M : Grid) : Prop where
  left : b < 41
  right : c < 41
  exact : ∀ i j, T.atVal (45*atPort c i + atPort b j) (M i j - corner d i j)

def erase (T : Trit) (i j : Fin 4) : Trit :=
  let Z := times 45 45 (offset T j.val) (offset T (45*i.val))
  T.plus (negIf (T.pos.testBit (45*i.val + j.val)) Z)

variable {T : Trit} {b c : ℕ} {d : K} {M : Grid} {i j : Fin 4}

theorem atPort_lt (h : b < 41) (i) : atPort b i < 45 := by
  cases i <;> simp only [atPort] <;> omega

theorem Frame.top (h : Frame T b c d M) (i j : Fin 4) :
    T.atVal (45*i.val + j.val) (M (some i) (some j)) := by
  simpa only [atPort,corner,sub_zero] using h.exact (some i) (some j)

theorem Frame.col (h : Frame T b c d M) (i : Fin 4) :
    T.atVal (45*i.val + (4+b)) (M (some i) none) := by
  simpa only [atPort,corner,sub_zero] using h.exact (some i) none

theorem Frame.row (h : Frame T b c d M) (j : Fin 4) :
    T.atVal (45*(4+c) + j.val) (M none (some j)) := by
  simpa only [atPort,corner,sub_zero] using h.exact none (some j)

theorem Frame.last (h : Frame T b c d M) : T.atVal (index b c) (M none none - d) :=
  h.exact none none

theorem Frame.step (h : Frame T b c d M) (nz : M (some i) (some j) ≠ 0) :
    Frame (erase T i j) b c d (pivot M (some i) (some j)) := by
  refine ⟨h.left,h.right,?_⟩
  intro r s
  have hc : (offset T j.val).atVal (45*atPort c r) (M r (some j)) := by
    apply offset_at
    rw [add_comm]
    have h₀ : corner d r (some j) = 0 := by cases r <;> rfl
    simpa only [h₀,sub_zero,atPort] using h.exact r (some j)
  have hr : (offset T (45*i.val)).atVal (atPort b s) (M (some i) s) := by
    apply offset_at
    simpa only [corner,sub_zero,atPort] using h.exact (some i) s
  have prod := times_at (atPort_lt h.right r) (atPort_lt h.left s) hc hr
  have he := (h.exact r s).add (negIf_at (T.pos.testBit (45*i.val + j.val)) prod)
  unfold erase
  convert he using 1
  rw [(h.top i j).1,pivot]
  rcases (show ∀ x : K, x ≠ 0 → x = 1 ∨ x = -1 by decide) _ nz with e|e <;>
    rw [e] <;> first | rw [ite_eq_left (by decide)]; ring | rw [ite_eq_right (by decide)]; ring

end QuaternionComplexity.Slice
