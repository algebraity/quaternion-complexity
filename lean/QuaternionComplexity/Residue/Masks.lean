import QuaternionComplexity.Residue.Units

/-! Simultaneous diagonal and orthogonality tests. All diagonal
equations on the same term use one common sign. This retains the
relative coefficients across several tight slices. -/
namespace QuaternionComplexity.R3
open Imag

def unitAt (i : Fin 4) (c : K) : Trit :=
  if c = 0 then Trit.empty else if c = 1 then unit i else (unit i).opp

theorem unitAt_exact (i : Fin 4) (c : K) : Exact (unitAt i c) (c • axis i) := by
  rcases (show ∀ a : K, a = 0 ∨ a = 1 ∨ a = -1 by decide) c with rfl|rfl|rfl
  · rw [zero_smul];exact exact_zero
  · rw [one_smul];exact unit_exact i
  rw [neg_one_smul];exact (unit_exact i).neg

def tab (x : W) : Trit :=
  ((unitAt 0 (x 0)).plus (unitAt 1 (x 1))).plus ((unitAt 2 (x 2)).plus (unitAt 3 (x 3)))

theorem tab_exact (x : W) : Exact (tab x) x := by
  have e : x 0 • axis 0 + x 1 • axis 1 + (x 2 • axis 2 + x 3 • axis 3) = x := by
    funext i;fin_cases i <;> simp [axis]
  conv_rhs => rw [← e]
  exact (unitAt_exact 0 (x 0) |>.add (unitAt_exact 1 (x 1)) |>.add
    ((unitAt_exact 2 (x 2)).add (unitAt_exact 3 (x 3))))

def hit (t : Trit) (v : K) : ℕ :=
  if v = 0 then zeroMask t else if v = 1 then t.pos else t.neg

theorem hit_bit {t : Trit} {i v} (hi : i < 1681) (hv : t.atVal i v) :
    Bit (hit t v) i := by
  rcases (show ∀ a : K, a = 0 ∨ a = 1 ∨ a = -1 by decide) v with rfl|rfl|rfl
  · exact bit_drop.mpr ⟨bit_range.mpr hi,fun he => hv.live.mp he rfl⟩
  · exact hv.1
  exact hv.2

def meet (f : W → ℕ) : List W → ℕ
  | [] => full
  | x::xs => f x &&& meet f xs

theorem meet_good {i} {xs : List W} {f} (hi : i < 1681)
    (h : ∀ x ∈ xs, Bit (f x) i) : Bit (meet f xs) i := by
  induction xs with
  | nil => exact bit_range.mpr hi
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    exact bit_and.mpr ⟨h.1,ih h.2⟩

def diag (xs : List W) :=
  meet (fun x => hit (tab x) (pairing x x)) xs |||
  meet (fun x => hit (tab x) (-pairing x x)) xs

def off (xs : List W) (i : ℕ) := meet (fun x => avoid (tab x) i) xs

def Along (xs : List W) (p : Spot) := ∀ x ∈ xs, On x p
def Separate (xs : List W) (p q : Spot) := ∀ x ∈ xs, Apart x p q

variable {xs : List W} {p q : Spot}

theorem Along.bit (h : Along xs p) : Bit (diag xs) (num p) := by
  have hi : num p < 1681 := ix_lt _ _
  obtain ⟨s,hs,ha⟩ := canon_smul (.inr rfl) p.b
  obtain ⟨t,ht,hb⟩ := canon_smul (.inr rfl) p.c
  have he (x) (hx : x ∈ xs) :
      s*t*tri x (pt 4 (label p.b)) (pt 4 (label p.c)) = pairing x x := by
    have hh := h x hx
    rwa [On,ha,hb,tri_scale] at hh
  apply bit_or.mpr
  rcases (show ∀ a : K, a ≠ 0 → a = 1 ∨ a = -1 by decide) _ (mul_ne_zero hs ht) with e|e
  · left
    apply meet_good hi
    intro x hx
    rw [← he x hx,e,one_mul]
    exact hit_bit hi ((tab_exact x).cell _ _)
  right
  apply meet_good hi
  intro x hx
  rw [← he x hx,e,neg_one_mul,neg_neg]
  exact hit_bit hi ((tab_exact x).cell _ _)

theorem Separate.bit (h : Separate xs p q) : Bit (off xs (num p)) (num q) :=
  meet_good (ix_lt _ _) (fun x hx => (tab_exact x).avoid (h x hx))

theorem Separate.symm (h : Separate xs p q) : Separate xs q p :=
  fun x hx => (h x hx).symm

end QuaternionComplexity.R3
