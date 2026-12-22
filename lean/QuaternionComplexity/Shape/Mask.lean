import QuaternionComplexity.Shape.Weights

/-! The graph certificates store each set of ports as a natural number.
No decoding convention or externally supplied table is trusted. -/
namespace QuaternionComplexity.Shape
open Imag Finset

abbrev Raw := List ℕ

def unpack (N m : ℕ) : Mask N := univ.filter (fun i => Bit m i.val)

variable {N n i m u : ℕ} {w : Weights N} {S : Mask N}

@[simp] theorem mem_unpack {i : Fin N} : i ∈ unpack N m ↔ Bit m i.val := by
  simp [unpack]

def write (L : List (Fin N)) (p : Fin N → Bool) (f : Fin N → ℕ) :=
  L.foldr (fun i z => if p i then 2^(f i) ||| z else z) 0

theorem bit_write {L : List (Fin N)} {p f} :
    Bit (write L p f) i ↔ ∃ j ∈ L, p j = true ∧ f j = i := by
  unfold write
  induction L with
  | nil => simp
  | cons a l ih =>
    by_cases ha : p a = true <;> simp [ha,ih]

def pack (S : Mask N) :=
  write (List.finRange N) (fun i => decide (i ∈ S)) Fin.val % 2^N

theorem pack_lt (S : Mask N) : pack S < 2^N := Nat.mod_lt _ (by positivity)

@[simp] theorem unpack_pack (S : Mask N) : unpack N (pack S) = S := by
  ext i
  rw [mem_unpack,pack,Bit,Nat.testBit_mod_two_pow]
  simp only [decide_eq_true i.isLt,Bool.true_and]
  change Bit _ _ ↔ _
  simp [bit_write,Fin.val_inj]

def decode (N : ℕ) (E : Raw) : Graph N := E.map (unpack N)

def send (f : Fin N → Fin N) (m : ℕ) :=
  write (List.finRange N) (fun i => m.testBit i.val) (fun i => (f i).val)

theorem unpack_send (π : Equiv.Perm (Fin N)) (m : ℕ) :
    unpack N (send π m) = (unpack N m).map π.toEmbedding := by
  ext i
  simp only [mem_unpack,send,bit_write,mem_map,Equiv.toEmbedding_apply,Fin.val_inj]
  simp [Bit]

theorem rename_decode (π : Equiv.Perm (Fin N)) (E : Raw) :
    rename π (decode N E) = decode N (E.map (send π)) := by
  simp only [rename,decode,List.map_map,Function.comp_def,unpack_send]

def inners (E : Raw) (u : ℕ) := E.countP (fun m => m &&& u == m)

theorem inners_le (N : ℕ) (E : Raw) (u : ℕ) :
    inners E u ≤ hits (decode N E) (unpack N u) := by
  induction E with
  | nil => simp [inners,hits,decode]
  | cons m L ih =>
    simp only [inners,hits,decode,List.map_cons,List.countP_cons,beq_iff_eq,decide_eq_true_eq]
    refine Nat.add_le_add ih ?_
    split
    · next h =>
      have s : unpack N m ⊆ unpack N u := by
        intro i hi
        rw [mem_unpack,← h] at hi
        exact mem_unpack.mpr (bit_and.mp hi).2
      simp [s]
    exact Nat.zero_le _

/-- Four bits are enough for both mass and cardinality. -/
def entry (t u : ℕ) := (t >>> (4*u)) % 16

structure Counts where
  card : ℕ
  mass : ℕ

def Counts.Valid (t : Counts) (w : Weights N) :=
  ∀ i : Fin (2^N), (unpack N i).card = entry t.card i ∧
    Shape.mass w (unpack N i) = entry t.mass i

def Counts.options (t : Counts) (N : ℕ) :=
  (List.range (2^N)).filter fun m => entry t.card m == 2 || entry t.card m == 3

theorem Counts.includes {t : Counts} (h : t.Valid w) (s : S.card = 2 ∨ S.card = 3) :
    pack S ∈ t.options N := by
  have e := (h ⟨_,pack_lt S⟩).1
  simp only [unpack_pack] at e
  simpa only [options,List.mem_filter,List.mem_range,Bool.or_eq_true,beq_iff_eq,← e] using
    And.intro (pack_lt S) s

def Counts.violates (t : Counts) (N n : ℕ) (E : Raw) (u : ℕ) : Bool :=
  decide (u < 2^N) && decide (n < entry t.mass u + H.required (entry t.card u - inners E u))

theorem Counts.excludes {t : Counts} {E} (h : t.Valid w) (a : Allowed n w (decode N E)) :
    ¬ t.violates N n E u := by
  simp only [violates,Bool.and_eq_true,decide_eq_true_eq,not_and,not_lt]
  intro hu
  obtain ⟨hc,hm⟩ := h ⟨u,hu⟩
  change (unpack N u).card = entry t.card u at hc
  change Shape.mass w (unpack N u) = entry t.mass u at hm
  rw [← hc,← hm]
  exact le_trans (Nat.add_le_add_left (mono_required
    (Nat.sub_le_sub_left (inners_le N E u) _)) _) (a _)

end QuaternionComplexity.Shape
