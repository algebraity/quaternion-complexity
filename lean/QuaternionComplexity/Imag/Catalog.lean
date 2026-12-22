import QuaternionComplexity.Imag.Code

/-! A stage catalog is a finite family of possible sets of projective
directions. Its columns are bit sets indexed by the family. A checked
transition covers every choice of two existing wires and every sign. -/
namespace QuaternionComplexity.Imag
open Finset

def Bit (mask i : ℕ) : Prop := mask.testBit i = true

instance (x i : ℕ) : Decidable (Bit x i) := inferInstanceAs (Decidable (x.testBit i = true))

variable {x y i j m g : ℕ}
@[simp] theorem bit_and : Bit (x &&& y) i ↔ Bit x i ∧ Bit y i := by simp [Bit,Nat.testBit_and]
@[simp] theorem bit_or : Bit (x ||| y) i ↔ Bit x i ∨ Bit y i := by simp [Bit,Nat.testBit_or]
@[simp] theorem bit_pow : Bit (2^x) i ↔ x = i := by simp [Bit,Nat.testBit_two_pow]
@[simp] theorem bit_range : Bit (2^x - 1) i ↔ i < x := by simp [Bit,Nat.testBit_two_pow_sub_one]
@[simp] theorem bit_zero : ¬Bit 0 i := by simp [Bit]
theorem Bit.ne (h : Bit x i) : x ≠ 0 := by rintro rfl;exact bit_zero h

structure Catalog where
  size : ℕ
  col : ℕ → ℕ

def Catalog.all (T : Catalog) := 2^T.size - 1

def Catalog.covers (T : Catalog) (m g : ℕ) :=
  ∀ k ≤ g, ∀ S : Set (Vec m ℚ), Pool k S →
    ∃ i < T.size, ∀ x ∈ S, ∃ u, Reduce x u ∧ Bit (T.col (label u)) i

theorem Catalog.base {T : Catalog} (sm : Small m) (h : 0 < T.size)
    (axes : ∀ i : Fin m, Bit (T.col (3^i.val)) 0) : T.covers m 0 := by
  intro k hk S hS
  have : k = 0 := by omega
  subst k
  cases hS
  refine ⟨0,h,?_⟩
  rintro _ ⟨i,rfl⟩
  exact ⟨_,Reduce.axis i,by rw [axis_label sm];exact axes i⟩

def Catalog.members (T : Catalog) (m i : ℕ) : List ℕ :=
  (List.range (mid m + 1)).filter (fun x => (T.col x).testBit i)

theorem Catalog.mem {T : Catalog} {a : ℕ} :
    a ∈ T.members m i ↔ a ≤ mid m ∧ Bit (T.col a) i := by
  simp only [members,List.mem_filter,List.mem_range,Nat.lt_succ_iff,Bit]

def Catalog.meet (T : Catalog) : List ℕ → ℕ
  | [] => T.all
  | a::l => T.col a &&& T.meet l

theorem Catalog.meet_bit {T : Catalog} {l : List ℕ} :
    Bit (T.meet l) i ↔ i < T.size ∧ ∀ a ∈ l, Bit (T.col a) i := by
  induction l with
  | nil => simp [meet,all]
  | cons a l ih => simp only [meet,bit_and,ih,List.forall_mem_cons]; tauto

def joinLabel (m i j : ℕ) (b : Bool) :=
  label (pt m i + if b then pt m j else -pt m j)

abbrev JoinTable := ℕ → ℕ → Bool → ℕ

def ExactTable (m : ℕ) (f : JoinTable) :=
  ∀ i j, i ≤ mid m → j ≤ mid m → ∀ b, f i j b = joinLabel m i j b

def transition (m : ℕ) (f : JoinTable) (S T : Catalog) (i : ℕ) : Bool :=
  let L := S.members m i
  let A := T.meet L
  (A != 0) && L.all (fun x => L.all (fun y =>
    (A &&& T.col (f x y true) != 0) && (A &&& T.col (f x y false) != 0)))

theorem transition_sound {f} {S T : Catalog} (sm : Small m) (hf : ExactTable m f)
    (he : transition m f S T i)
    (active : Option (Vec m K × Vec m K))
    (ha : ∀ p ∈ active, Bit (S.col (label p.1)) i ∧ Bit (S.col (label p.2)) i) :
    ∃ j < T.size, (∀ u : Vec m K, Bit (S.col (label u)) i → Bit (T.col (label u)) j) ∧
      ∀ p ∈ active, Bit (T.col (label (p.1 + p.2))) j := by
  let L := S.members m i
  let A := T.meet L
  have transfer {j} (h : Bit A j) : j < T.size ∧
      ∀ u : Vec m K, Bit (S.col (label u)) i → Bit (T.col (label u)) j :=
    ⟨(Catalog.meet_bit.mp h).1,fun u hu => (Catalog.meet_bit.mp h).2 _
      (Catalog.mem.mpr ⟨(canonical sm u).1,hu⟩)⟩
  simp only [transition,Bool.and_eq_true,bne_iff_ne,List.all_eq_true] at he
  cases active with
  | none =>
    obtain ⟨h₁,h₂⟩ := transfer (j := A.log2) (Nat.testBit_log2 he.1)
    exact ⟨_,h₁,h₂,by simp⟩
  | some p =>
    obtain ⟨ha,hb⟩ := ha p rfl
    obtain ⟨au,ea⟩ := canonical sm p.1
    obtain ⟨bv,eb⟩ := canonical sm p.2
    have hr := he.2 _ (Catalog.mem.mpr ⟨au,ha⟩) _ (Catalog.mem.mpr ⟨bv,hb⟩)
    rw [hf _ _ au bv,hf _ _ au bv] at hr
    have nz : A &&& T.col (label (p.1 + p.2)) ≠ 0 := by
      rcases ea with e|e <;> rcases eb with k|k
      · exact (show label (p.1+p.2) = joinLabel m (label p.1) (label p.2) true
          from congrArg label (congrArg₂ (· + ·) e k)) ▸ hr.1
      · have hh : label (p.1+p.2) = joinLabel m (label p.1) (label p.2) false :=
          congrArg label (congrArg₂ (· + ·) e k)
        rw [hh];exact hr.2
      · have hh : label (p.1+p.2) = joinLabel m (label p.1) (label p.2) false := by
          rw [← neg_label sm,neg_add,show -p.1 = pt m (label p.1) from neg_eq_iff_eq_neg.mpr e]
          exact congrArg label (congrArg₂ (· + ·) rfl (congrArg Neg.neg k))
        rw [hh];exact hr.2
      have hh : label (p.1+p.2) = joinLabel m (label p.1) (label p.2) true := by
        rw [← neg_label sm,neg_add]
        exact congrArg label (congrArg₂ (· + ·) (neg_eq_iff_eq_neg.mpr e) (neg_eq_iff_eq_neg.mpr k))
      rw [hh];exact hr.1
    obtain ⟨h₁,h₂⟩ := bit_and.mp (show Bit _ _ from Nat.testBit_log2 nz)
    obtain ⟨hj,hs⟩ := transfer h₁
    exact ⟨_,hj,hs,by simpa using h₂⟩

end QuaternionComplexity.Imag
