import QuaternionComplexity.Residue.Masks
import QuaternionComplexity.Residue.Costs

/-! Search over unordered pairs of terms. A pair may contain the
same projective pair twice. The test for order is non-strict. -/
namespace QuaternionComplexity.R3
open Imag

structure Duo where
  a : Spot
  b : Spot

structure Good (s : Scope) (xs : List W) (d : Duo) : Prop where
  a : s.holds d.a
  b : s.holds d.b
  left : Along xs d.a
  right : Along xs d.b
  sep : Separate xs d.a d.b

structure Cross (x : W) (d e : Duo) : Prop where
  aa : Apart x d.a e.a
  ab : Apart x d.a e.b
  ba : Apart x d.b e.a
  bb : Apart x d.b e.b

abbrev PairId := ℕ × ℕ

def Duo.id (d : Duo) : PairId := (num d.a,num d.b)
def Duo.code (d : Duo) : PairId := if num d.a ≥ num d.b then d.id else d.id.swap

def push (p : PairId) (l : List ℕ) := p.1 :: p.2 :: l
def clear (x : W) (p : PairId) := avoid (tab x) p.1 &&& avoid (tab x) p.2

def pick (xs : List W) (M : ℕ) (k : PairId → Bool) :=
  every (fun a => every (fun b => k (a,b)) 256
    (diag xs &&& M &&& off xs a &&& (2^(a+1)-1))) 256 (diag xs &&& M)

def Contains (M : ℕ) (d : Duo) := Bit M (num d.a) ∧ Bit M (num d.b)

variable {s : Scope} {x y : W} {xs : List W} {d e : Duo} {M N : ℕ} {l : List ℕ}

theorem Good.kept (h : Good s xs d) (hl : Kept s l) : Kept s (push d.id l) :=
  (hl.cons h.b).cons h.a

theorem Good.stored (h : Good s xs d) (hl : Kept s l) : Kept s (push d.code l) := by
  unfold Duo.code
  split
  · exact h.kept hl
  exact (hl.cons h.a).cons h.b

theorem Cross.direct (h : Cross x d e) : Contains (clear x d.id) e :=
  ⟨bit_and.mpr ⟨(tab_exact _).avoid h.aa,(tab_exact _).avoid h.ba⟩,
    bit_and.mpr ⟨(tab_exact _).avoid h.ab,(tab_exact _).avoid h.bb⟩⟩

theorem Cross.cleared (h : Cross x d e) : Contains (clear x d.code) e := by
  unfold Duo.code
  split
  · exact h.direct
  simp only [clear,Prod.fst_swap,Prod.snd_swap,Nat.and_comm (avoid _ d.id.2)]
  exact h.direct

theorem Cross.rev (h : Cross (x-y) d e) : Cross (y-x) e d := by
  rw [← neg_sub]
  exact ⟨h.aa.symm.neg,h.ba.symm.neg,h.ab.symm.neg,h.bb.symm.neg⟩

theorem Contains.both (h : Contains M d) (k : Contains N d) : Contains (M &&& N) d :=
  ⟨bit_and.mpr ⟨h.1,k.1⟩,bit_and.mpr ⟨h.2,k.2⟩⟩

theorem contains_full (d) : Contains full d :=
  ⟨bit_range.mpr (ix_lt _ _),bit_range.mpr (ix_lt _ _)⟩

theorem pick_good {k} (h : pick xs M k) (g : Good s xs d) (c : Contains M d) :
    k d.code := by
  have ha := bit_and.mpr ⟨g.left.bit,c.1⟩
  have hb := bit_and.mpr ⟨g.right.bit,c.2⟩
  unfold pick at h
  unfold Duo.code
  split
  · have h₁ := every_good h ha
    have h₂ := every_good h₁ (bit_and.mpr ⟨bit_and.mpr ⟨hb,g.sep.bit⟩,
      bit_range.mpr (by omega : num d.b < num d.a + 1)⟩)
    exact h₂
  have h₁ := every_good h hb
  have h₂ := every_good h₁ (bit_and.mpr ⟨bit_and.mpr ⟨ha,g.sep.symm.bit⟩,
    bit_range.mpr (by omega : num d.a < num d.b + 1)⟩)
  exact h₂

end QuaternionComplexity.R3
