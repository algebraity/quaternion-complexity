import QuaternionComplexity.Slice.Projection

/-! Return two candidate masks for the two possible corner signs.
An invalid pivot cannot exclude a candidate. -/
namespace QuaternionComplexity.Slice
open Imag

def sign (s : Bool) : K := if s then -1 else 1
def Has (A : Trit) (s : Bool) (i : ℕ) := Bit (if s then A.neg else A.pos) i
def same (X : ℕ) : Trit := ⟨X,X⟩
def meet (X Y : Trit) : Trit := ⟨X.pos &&& Y.pos,X.neg &&& Y.neg⟩
def both := same sheet

def residual (T : Trit) : Trit :=
  if common T = 0 then
    let E := vertical T ||| horizontal T
    ⟨dropBits T.neg E,dropBits T.pos E⟩
  else Trit.empty

def sieve : ℕ → Trit → ℕ → Trit
  | 0, T, _ => residual T
  | k+1, T, u =>
    let i := Fin.ofNat 4 (u >>> 2)
    let j := Fin.ofNat 4 u
    if T.nonzero.testBit (45*i.val + j.val) then
      sieve k (erase T i j) (u >>> 4)
    else if k = 0 ∧ common T = 0 then
      same (dropBits sheet (vertical T &&& horizontal T))
    else both

variable {b c i k u : ℕ} {s z : Bool} {T X Y : Trit} {M : Grid}

theorem sign_ne (b) : sign b ≠ 0 := by cases b <;> decide

theorem sign_mul (s z : Bool) : sign (s ^^ z) = sign s * sign z := by
  cases s <;> cases z <;> decide

theorem has_same {m : ℕ} : Has (same m) s i ↔ Bit m i := by cases s <;> rfl

theorem has_meet : Has (meet X Y) s i ↔ Has X s i ∧ Has Y s i := by
  cases s <;> exact bit_and

theorem Has.negIf (h : Has X (s ^^ z) i) : Has (negIf z X) s i := by
  cases s <;> cases z <;> exact h

theorem Frame.residual (h : Frame T b c (sign s) M) (r : Thin 0 M) :
    Has (residual T) s (index b c) := by
  rw [Slice.residual,ite_eq_left (h.top_zero.mpr (fun _ _ => r.zero _ _))]
  have hv := trit_at.mp h.last
  rw [r.zero,zero_sub] at hv
  cases s
  · exact bit_drop.mpr ⟨hv.2.mpr rfl,h.clear r⟩
  exact bit_drop.mpr ⟨hv.1.mpr (neg_neg 1),h.clear r⟩

theorem Frame.sieve (h : Frame T b c (sign s) M) (r : Thin k M) :
    Has (sieve k T u) s (index b c) := by
  induction k generalizing T u M with
  | zero => exact h.residual r
  | succ k ih =>
    rw [Slice.sieve]
    split
    · next e => exact ih (h.step ((h.top _ _).live.mp e)) (r.pivot ((h.top _ _).live.mp e))
    split
    · next e =>
      obtain ⟨rfl,he⟩ := e
      exact has_same.mpr (bit_drop.mpr ⟨bit_range.mpr (index_lt h.left h.right),h.forbidden r he⟩)
    exact has_same.mpr (bit_range.mpr (index_lt h.left h.right))

end QuaternionComplexity.Slice
