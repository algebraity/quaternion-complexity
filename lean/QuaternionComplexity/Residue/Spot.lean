import QuaternionComplexity.Residue.Bits
import QuaternionComplexity.Imag.Paths44

/-! Record the two factors opposite a tight slice. Its diagonal
identity uses the scalar absorbed in the second factor. All gate costs
only need the projective labels of the two factors. -/
namespace QuaternionComplexity.R3
open Imag

def prod (u v : W) : W := conjQ (hamilton u v)
def tri (x u v : W) := pairing (prod u v) x

structure Spot where
  b : W
  c : W

def ix (a b : W) := 41 * label a + label b
def num (s : Spot) := ix s.b s.c

def On (x : W) (s : Spot) := tri x s.b s.c = pairing x x
def Apart (x : W) (s t : Spot) := tri x s.b t.c = 0 ∧ tri x t.b s.c = 0

def Held (A : Set W) (k : ℕ) :=
  ∃ S, Pool k S ∧ ∀ u ∈ A, u = 0 ∨ ∃ x, Ready S x ∧ Reduce x u

structure Scope where
  L : Set W
  R : Set W

def Scope.holds (s : Scope) (t : Spot) := t.b ∈ s.L ∧ t.c ∈ s.R

def Low (s : Scope) := (Held s.L 3 ∧ Held s.R 5) ∨ (Held s.L 5 ∧ Held s.R 3) ∨
  (Held s.L 4 ∧ Held s.R 4)

def Mid (s : Scope) := Held s.L 4 ∧ Held s.R 4

variable {a b c d x : W} {p q : Spot}

theorem lab_lt (x : W) : label x < 41 := Nat.lt_succ_of_le (canonical (.inr rfl) x).1

@[simp] theorem num_left (p : Spot) : num p / 41 = label p.b := by
  have := lab_lt p.c
  unfold num ix; omega

@[simp] theorem num_right (p : Spot) : num p % 41 = label p.c := by
  have := lab_lt p.c
  unfold num ix; omega

theorem ix_lt (a b : W) : ix a b < 1681 := by
  have := lab_lt a
  have := lab_lt b
  unfold ix; omega

theorem tri_scale (x a b : W) (s t : K) :
    tri x (s • a) (t • b) = s*t*tri x a b := by
  simp [tri,prod,hamilton,conjQ,pairing,Fin.sum_univ_succ]
  ring

theorem tri_pt_zero (h : tri x a b = 0) :
    tri x (pt 4 (label a)) (pt 4 (label b)) = 0 := by
  obtain ⟨s,hs,ha⟩ := canon_smul (.inr rfl) a
  obtain ⟨t,ht,hb⟩ := canon_smul (.inr rfl) b
  rw [ha,hb,tri_scale] at h
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hs ht)

def Exact (t : Trit) (x : W) :=
  ∀ i j : Fin 41, t.atVal (41*i.val+j.val) (tri x (pt 4 i.val) (pt 4 j.val))

instance (t : Trit) (x : W) : Decidable (Exact t x) := by unfold Exact;infer_instance

variable {t u : Trit}

theorem Exact.add {y} (h : Exact t x) (k : Exact u y) : Exact (t.plus u) (x+y) := by
  intro i j
  rw [tri,← innerLin_apply,map_add]
  exact (h i j).add (k i j)

theorem Exact.neg (h : Exact t x) : Exact t.opp (-x) := by
  intro i j
  rw [tri,← innerLin_apply,map_neg]
  exact (h i j).opp

theorem exact_zero : Exact Trit.empty 0 := by
  intro i j
  rw [tri,pairing_zero]
  exact ⟨by simp [Trit.empty],by simp [Trit.empty]⟩

theorem Exact.cell (h : Exact t x) (a b : W) :
    t.atVal (ix a b) (tri x (pt 4 (label a)) (pt 4 (label b))) :=
  h ⟨_,lab_lt a⟩ ⟨_,lab_lt b⟩

def zeroMask (t : Trit) := dropBits full t.nonzero
def avoid (t : Trit) (p : ℕ) := crossMask (zeroMask t) p

theorem Exact.zero (h : Exact t x) (e : tri x a b = 0) : Bit (zeroMask t) (ix a b) :=
  bit_drop.mpr ⟨bit_range.mpr (ix_lt _ _),fun he => (h.cell a b).live.mp he (tri_pt_zero e)⟩

theorem Exact.avoid (h : Exact t x) (e : Apart x p q) : Bit (avoid t (num p)) (num q) :=
  crossMask_bit (lab_lt _) (lab_lt _) (lab_lt _) (h.zero e.1) (h.zero e.2)

theorem Apart.symm (h : Apart x p q) : Apart x q p := ⟨h.2,h.1⟩

theorem Apart.neg (h : Apart x p q) : Apart (-x) p q := by
  simp only [Apart,tri,← innerLin_apply,map_neg,neg_eq_zero]
  exact h

end QuaternionComplexity.R3
