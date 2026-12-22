import QuaternionComplexity.Slice.Closure

/-! Four explicit obstructions to building a five-direction set in
five instructions. The masks are used only to detect containment. -/
namespace QuaternionComplexity.Slice
open Imag R3 Finset

def Seen (A : Set W) (m : ℕ) := ∀ j, Bit m j → Present A j

def needsSix (m : ℕ) := m &&& 0x242002010 == 0x242002010 ||
  m &&& 0x800240c00 == 0x800240c00 ||
  m &&& 0x2022104 == 0x2022104 ||
  m &&& 0x1881200000 == 0x1881200000

variable {A : Set W} {k m : ℕ}

theorem Seen.insert {j} (h : Seen A m) (hp : Present A j) : Seen A (m ||| 2^j) := by
  intro i hi
  rcases bit_or.mp hi with hi|hi
  · exact h i hi
  exact bit_pow.mp hi ▸ hp

theorem Seen.exclude {z u} {E : Finset ℕ} (h : Seen A m) (hh : Held A k) (hk : k ≤ 5)
    (he : Blocked E z) (hu : ∀ i ∈ E, Bit u i) (e : m &&& u = u) : False := by
  refine obstruction hh hk he fun i hi => h i ((bit_and (y := u)).mp ?_).1
  rw [e];exact hu i hi

private theorem ban0 : Blocked {4,13,25,30,33} 33 := by decide +kernel

private theorem mask0 : ∀ i ∈ ({4,13,25,30,33} : Finset ℕ), Bit 0x242002010 i := by decide +kernel

private theorem ban1 : Blocked {10,11,18,21,35} 11 := by decide +kernel

private theorem mask1 : ∀ i ∈ ({10,11,18,21,35} : Finset ℕ), Bit 0x800240c00 i := by decide +kernel

private theorem ban2 : Blocked {2,8,13,17,25} 17 := by decide +kernel

private theorem mask2 : ∀ i ∈ ({2,8,13,17,25} : Finset ℕ), Bit 0x2022104 i := by decide +kernel

private theorem ban3 : Blocked {21,24,31,35,36} 31 := by decide +kernel

private theorem mask3 : ∀ i ∈ ({21,24,31,35,36} : Finset ℕ), Bit 0x1881200000 i := by decide +kernel

theorem Seen.five (h : Seen A m) (hh : Held A k) (hk : k ≤ 5) :
    needsSix m = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  simp only [needsSix,Bool.or_eq_true,beq_iff_eq,or_assoc] at he
  rcases he with e|e|e|e
  · exact h.exclude hh hk ban0 mask0 e
  · exact h.exclude hh hk ban1 mask1 e
  · exact h.exclude hh hk ban2 mask2 e
  · exact h.exclude hh hk ban3 mask3 e

end QuaternionComplexity.Slice
