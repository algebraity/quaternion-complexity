import QuaternionComplexity.Residue.Spot

/-! The remaining two modes of an eleven-term decomposition have
either four gates each, or three and five. For the five-gate case it
suffices to forget the dependencies of the last gate. -/
namespace QuaternionComplexity.R3
open Imag

def Realized (A : Set W) (l : List ℕ) := ∀ i ∈ l, ∃ v ∈ A, label v = i

def Kept (s : Scope) (l : List ℕ) := ∀ i ∈ l, ∃ p, s.holds p ∧ num p = i

def lhs (l : List ℕ) := l.map (· / 41)
def rhs (l : List ℕ) := l.map (· % 41)

/-- Store the columns contiguously for random access during reduction. -/
def columns (T : Catalog) : ℕ → ℕ
  | 0 => 0
  | i+1 => T.col i + (columns T i <<< T.size)

def packed (T : Catalog) : Catalog :=
  ⟨T.size,fun k => ((columns T 41 >>> (T.size*(40-k))) &&& T.all)⟩

theorem packed_covers {T : Catalog} {g} (c : T.covers 4 g)
    (he : ∀ j : Fin 41, (packed T).col j.val = T.col j.val) : (packed T).covers 4 g := by
  intro k hk S hs
  obtain ⟨i,hi,h⟩ := c k hk _ hs
  refine ⟨i,hi,?_⟩
  intro x hx
  obtain ⟨u,hu,hb⟩ := h x hx
  refine ⟨u,hu,?_⟩
  rwa [show (packed T).col (label u) = T.col (label u) from he ⟨_,lab_lt u⟩]

theorem pack43 : (packed C43).covers 4 3 := packed_covers covers43 (by decide +kernel)
theorem pack44 : (packed C44).covers 4 4 := packed_covers covers44 (by decide +kernel)

def four (l : List ℕ) := (packed C44).meet l != 0

def five (l : List ℕ) := four l || l.any fun i => four (l.filter (· != i))

def fitsMid (l : List ℕ) := four (lhs l) && four (rhs l)

def fitsLow (l : List ℕ) := fitsMid l ||
  ((packed C43).meet (lhs l) != 0 && five (rhs l)) || ((packed C43).meet (rhs l) != 0 && five (lhs l))

def partialFits (l : List ℕ) := fitsMid l ||
  ((packed C43).meet (lhs l) != 0 || (packed C43).meet (rhs l) != 0)

variable {A : Set W} {l : List ℕ} {s : Scope} {T : Catalog} {k : ℕ} {p : Spot}

theorem Kept.cons (h : Kept s l) (hp : s.holds p) : Kept s (num p::l) := by
  rw [Kept,List.forall_mem_cons]
  exact ⟨⟨p,hp,rfl⟩,h⟩

theorem Kept.left (h : Kept s l) : Realized s.L (lhs l) := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  obtain ⟨p,hp,rfl⟩ := h _ hj
  exact ⟨p.b,hp.1,(num_left p).symm⟩

theorem Kept.right (h : Kept s l) : Realized s.R (rhs l) := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  obtain ⟨p,hp,rfl⟩ := h _ hj
  exact ⟨p.c,hp.2,(num_right p).symm⟩

theorem Held.fits (h : Held A k) (hl : Realized A l) (c : T.covers 4 k)
    (hz : T.col 0 = T.all) : T.meet l ≠ 0 := by
  obtain ⟨S,hS,ha⟩ := h
  obtain ⟨i,hi,hw⟩ := c k le_rfl _ hS
  apply Bit.ne (i := i)
  refine Catalog.meet_bit.mpr ⟨hi,?_⟩
  intro j hj
  obtain ⟨v,hv,rfl⟩ := hl _ hj
  rcases ha v hv with rfl|⟨x,hx,he⟩
  · rw [(zero_label (.inr rfl) _).mpr rfl,hz]
    exact bit_range.mpr hi
  obtain ⟨u,hu,hb⟩ := Catalog.wires.ready (.inr rfl) hw hx
  rwa [he.unique hu]

theorem Held.four (h : Held A 4) (hl : Realized A l) : four l :=
  bne_iff_ne.mpr (h.fits hl pack44 (by decide +kernel))

theorem Held.five (h : Held A 5) (hl : Realized A l) : five l := by
  obtain ⟨S,hS,ha⟩ := h
  cases hS with
  | @gate _ S x y p hx hy =>
    obtain ⟨_,_,hw⟩ := covers44 _ le_rfl _ p
    obtain ⟨u,hu,_⟩ := Catalog.wires.ready (.inr rfl) hw hx
    obtain ⟨v,hv,_⟩ := Catalog.wires.ready (.inr rfl) hw hy
    let z := label (u+v)
    let B := {w ∈ A | label w ≠ z}
    have hb : Held B 4 := by
      refine ⟨S,p,?_⟩
      rintro w ⟨hw,ne⟩
      rcases ha w hw with h|⟨r,⟨a,sa,b,hb,rfl⟩,he⟩
      · exact .inl h
      rcases Set.mem_insert_iff.mp hb with rfl|hb
      · obtain ⟨t,ht,hm⟩ := Mod3.scale sa
        exact (ne (by rw [he.unique (Reduce.scale hm (hu.add hv)),label_smul (.inr rfl) ht])).elim
      exact .inr ⟨_,⟨a,sa,b,hb,rfl⟩,he⟩
    have part (j) (hj : j ∈ l) (ne : j ≠ z) : ∃ w ∈ B, label w = j := by
      obtain ⟨w,hw,rfl⟩ := hl j hj
      exact ⟨w,⟨hw,ne⟩,rfl⟩
    rw [R3.five,Bool.or_eq_true]
    by_cases hz : z ∈ l
    · right
      refine List.any_eq_true.mpr ⟨z,hz,hb.four ?_⟩
      intro j hj
      obtain ⟨hj,ne⟩ := List.mem_filter.mp hj
      exact part j hj (bne_iff_ne.mp ne)
    exact .inl (hb.four (fun j hj => part j hj (by rintro rfl;contradiction)))

theorem Mid.fits (h : Mid s) (hl : Kept s l) : fitsMid l :=
  by rw [fitsMid,Bool.and_eq_true];exact ⟨h.1.four hl.left,h.2.four hl.right⟩

theorem Low.fits (h : Low s) (hl : Kept s l) : fitsLow l := by
  simp only [fitsLow,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne]
  rcases h with ⟨a,b⟩|⟨a,b⟩|h
  · exact .inl (.inr ⟨a.fits hl.left pack43 (by decide +kernel),b.five hl.right⟩)
  · exact .inr ⟨b.fits hl.right pack43 (by decide +kernel),a.five hl.left⟩
  exact .inl (.inl (Mid.fits h hl))

theorem Low.partialFits (h : Low s) (hl : Kept s l) : R3.partialFits l := by
  have hf := h.fits hl
  simp only [R3.partialFits,fitsLow,Bool.or_eq_true,Bool.and_eq_true] at hf ⊢
  tauto

end QuaternionComplexity.R3
