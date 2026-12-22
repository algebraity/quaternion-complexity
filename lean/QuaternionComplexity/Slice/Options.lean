import QuaternionComplexity.Slice.Twist

/-! Enumerate each signed product of nonzero projective directions
and just one representative of the zero product. The first selected
term also uses the coordinate-unit symmetry. -/
namespace QuaternionComplexity.Slice
open Imag

def options (L : ℕ) : Trit :=
  let M := tile 45 45 (stripe 45 45 - stripe 45 5) ((L >>> 1) <<< 5)
  ⟨M ||| 2^(index 0 0),M⟩

def allOptions := options (2^41-1)
def firstOptions := options anchor

set_option maxHeartbeats 4000000
private theorem options_all : ∀ (b c : Dir) (s : Bool), (Atom.mk b c s).Valid →
    (Atom.mk b c s).inMask allOptions := by
  unfold Atom.Valid Atom.inMask Has
  decide +kernel

private theorem options_first : ∀ (b c : Dir) (s : Bool), Bit anchor b.val →
    (Atom.mk b c s).Valid → (Atom.mk b c s).inMask firstOptions := by
  unfold Atom.Valid Atom.inMask Has
  decide +kernel

theorem Atom.Valid.all {p : Atom} (h : p.Valid) : p.inMask allOptions :=
  options_all p.b p.c p.neg h

theorem Atom.Valid.first {p : Atom} (h : p.Valid) (hb : Bit anchor p.b.val) :
    p.inMask firstOptions := options_first p.b p.c p.neg hb h

end QuaternionComplexity.Slice
