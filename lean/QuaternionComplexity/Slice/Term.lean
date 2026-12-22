import QuaternionComplexity.Slice.Digits

/-! Projective labels for both factors and one sign for the whole
product. All zero products are represented by one symbol. -/
namespace QuaternionComplexity.Slice
open Imag R3

abbrev Dir := Fin 41

def name (v : W) : Dir := ⟨_,lab_lt v⟩

structure Atom where
  b : Dir
  c : Dir
  neg : Bool

def Atom.idx (p : Atom) := index p.b p.c
def Atom.inMask (p : Atom) (T : Trit) := Has T p.neg p.idx
def Atom.Valid (p : Atom) :=
  (p.b.val ≠ 0 ∧ p.c.val ≠ 0) ∨ (p.b.val = 0 ∧ p.c.val = 0 ∧ p.neg = false)
def Present (A : Set W) (i : ℕ) := i = 0 ∨ ∃ v ∈ A, i = label v
def Atom.fromScope (p : Atom) (s : Scope) := Present s.L p.b ∧ Present s.R p.c
def coeff (a : Dir) (p : Atom) (x : Dir) := dot a x * sign p.neg
def term (a : Dir) (p : Atom) (x : Dir) : Mat :=
  fun i j => coeff a p x * pt 4 p.b i * pt 4 p.c j

def bottom : Atom := ⟨0,0,false⟩

theorem pt_zero : pt 4 0 = 0 := by decide +kernel

theorem bottom_zero (a x : Dir) (i j) : term a bottom x i j = 0 := by
  simp [term,bottom,pt_zero]

theorem encode {s : Scope} {p : Spot} (v : W) (h : s.holds p) :
    ∃ q : Atom, q.Valid ∧ q.fromScope s ∧ (q.b.val = 0 ∨ q.b = name p.b) ∧
      ∀ x i j, term (name v) q x i j =
        pairing v (pt 4 x) * pairing p.b (axis i) * pairing p.c (axis j) := by
  by_cases e : p.b = 0 ∨ p.c = 0
  · refine ⟨bottom,.inr ⟨rfl,rfl,rfl⟩,⟨.inl rfl,.inl rfl⟩,.inl rfl,?_⟩
    intro x i j;rcases e with e|e <;> simp [bottom_zero,e]
  obtain ⟨hb,hc⟩ := not_or.mp e
  obtain ⟨a,ha,ea⟩ := canon_smul (.inr rfl) v
  obtain ⟨b,hb',eb⟩ := canon_smul (.inr rfl) p.b
  obtain ⟨c,hc',ec⟩ := canon_smul (.inr rfl) p.c
  obtain ⟨z,hz⟩ := (show ∀ k : K, k ≠ 0 → ∃ z, sign z = k by decide)
    _ (mul_ne_zero (mul_ne_zero ha hb') hc')
  refine ⟨⟨name p.b,name p.c,z⟩,
    .inl ⟨(zero_label (.inr rfl) p.b).not.mpr hb,(zero_label (.inr rfl) p.c).not.mpr hc⟩,
    ⟨.inr ⟨_,h.1,rfl⟩,.inr ⟨_,h.2,rfl⟩⟩,.inr rfl,?_⟩
  intro x i j
  simp only [term,coeff,dot,name,hz,pairing_axis]
  conv_rhs => rw [ea,eb,ec,pairing_smul_left,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

variable {a x : Dir} {p : Atom}

theorem coeff_ne (h : dot a x ≠ 0) (p : Atom) : coeff a p x ≠ 0 :=
  mul_ne_zero h (sign_ne p.neg)

theorem term_zero (h : dot a x = 0) (p : Atom) (i j) : term a p x i j = 0 := by
  rw [term,coeff,h];simp

/-- One slice of the outer product, repeated for all 41 probes. -/
def atomTensor (a b c : ℕ) (s : Bool) : Trit :=
  negIf s (times 16 41 (line a) (times 4 4 (left b) (right c)))

theorem tensor_ok (a : Dir) (p : Atom) (x : Dir) (i j : Fin 4) :
    (atomTensor a p.b p.c p.neg).atVal (16*x.val+(4*i.val+j.val)) (term a p x i j) := by
  have h := times_at x.isLt (show 4*i.val+j.val < 16 by omega) (line_ok a x)
    (times_at i.isLt j.isLt (left_ok p.b i) (right_ok p.c j))
  unfold atomTensor
  convert negIf_at p.neg h using 1
  unfold term coeff sign
  cases p.neg <;> simp [mul_assoc]

end QuaternionComplexity.Slice
