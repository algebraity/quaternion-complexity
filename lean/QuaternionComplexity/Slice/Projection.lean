import QuaternionComplexity.Slice.Parallel

/-! Project the nonzero mask of the augmented matrices onto all
candidate borders. This detects a remaining nonzero row or column
without a separate search for each candidate. -/
namespace QuaternionComplexity.Slice
open Imag

def sheet := 2^2025-1
def any4 (w X : ℕ) := X ||| (X >>> w) ||| (X >>> (2*w)) ||| (X >>> (3*w))
def common (T : Trit) := any4 45 T.nonzero &&& 15
def vertical (T : Trit) := tile 45 45 sheet (any4 45 T.nonzero)
def horizontal (T : Trit) := tile 45 45 (any4 1 T.nonzero) sheet

variable {i w X b c : ℕ} {d : K} {T : Trit} {M : Grid}

theorem any_bit : Bit (any4 w X) i ↔ ∃ j : Fin 4, Bit X (w*j.val+i) := by
  simp [any4,Bit,Nat.testBit_or,Nat.testBit_shiftRight,Fin.exists_fin_succ,
    Nat.mul_comm w 2,Nat.mul_comm w 3]
  tauto

theorem index_lt (hb : b < 41) (hc : c < 41) : index b c < 2025 := by
  unfold index;omega

theorem Frame.vert (h : Frame T b c d M) :
    Bit (vertical T) (index b c) ↔ ∃ i, M (some i) none ≠ 0 := by
  have := h.left
  have := h.right
  rw [vertical,index,tile_bit (by omega) (by omega),sheet,bit_range,and_iff_right (by omega),
    any_bit]
  exact exists_congr fun i => (h.col i).live

theorem Frame.horiz (h : Frame T b c d M) :
    Bit (horizontal T) (index b c) ↔ ∃ i, M none (some i) ≠ 0 := by
  have := h.left
  have := h.right
  rw [horizontal,index,tile_bit (by omega) (by omega),sheet,bit_range,and_iff_left (by omega),
    any_bit]
  refine exists_congr fun i => ?_
  rw [one_mul,add_comm]
  exact (h.row i).live

theorem Frame.top_zero (h : Frame T b c d M) :
    common T = 0 ↔ ∀ i j, M (some i) (some j) = 0 := by
  have aux (i) : Bit (common T) i ↔ (∃ j : Fin 4, Bit T.nonzero (45*j.val+i)) ∧ i < 4 := by
    rw [common,bit_and,any_bit,show 15 = 2^4-1 by decide,bit_range]
  constructor
  · intro hz i j
    by_contra ne
    exact ((aux j.val).mpr ⟨⟨i,(h.top i j).live.mpr ne⟩,j.isLt⟩).ne hz
  intro hz
  by_contra ne
  obtain ⟨⟨i,hi⟩,hj⟩ := (aux _).mp (Nat.testBit_log2 ne)
  exact (h.top i ⟨_,hj⟩).live.mp hi (hz _ _)

theorem Frame.forbidden (h : Frame T b c d M) (r : Thin 1 M) (hz : common T = 0) :
    ¬Bit (vertical T &&& horizontal T) (index b c) := by
  rw [bit_and,h.vert,h.horiz]
  rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  exact (r.cross _ _ none none (h.top_zero.mp hz i j)).elim hi hj

theorem Frame.clear (h : Frame T b c d M) (r : Thin 0 M) :
    ¬Bit (vertical T ||| horizontal T) (index b c) := by
  rw [bit_or,h.vert,h.horiz]
  simp [r.zero]

end QuaternionComplexity.Slice
