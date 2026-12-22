import QuaternionComplexity.Rot.Strict

/-! Keep the actual wires and their precedence relation. Each product
stores two affine factors and each gate carries two rational weights.
These weights can be relaxed for the unit rotation lower bound. -/
noncomputable section
namespace QuaternionComplexity.Rot
open Finset
open scoped Classical

def source (u : Wire) := (∃ i, u = fun x => x i) ∨ u = fun _ => 1

variable {S : Set Wire} {G P : Finset Wire} {n m p g : ℕ} {F : Type*} [Field F] [CharZero F]

inductive History : Set Wire → Finset Wire → Finset Wire → Prop where
  | start {S : Set Wire} : (∀ f ∈ S, source f) → History S ∅ ∅
  | gate {S : Set Wire} {G P : Finset Wire} {u v : Wire} (a b : ℚ) : History S G P → u ∈ S → v ∈ S →
      History (insert (a • u + b • v) S) (insert (a • u + b • v) G) P
  | mul {S : Set Wire} {G P : Finset Wire} {u v : Wire} : History S G P → u ∈ S → v ∈ S →
      IsAffineForm u → IsAffineForm v →
      History (insert (u*v) S) G (insert (u*v) P)

theorem History.induct (h : History S G P) (R : Wire → Prop)
    (orig : ∀ u, source u → R u)
    (gate : ∀ (a b : ℚ) (u v : Wire), u ∈ S → v ∈ S →
      a • u + b • v ∈ G → R u → R v → R (a • u + b • v))
    (mul : ∀ u v : Wire, u ∈ S → v ∈ S → IsAffineForm u → IsAffineForm v →
      u*v ∈ P → R u → R v → R (u*v)) :
    ∀ u ∈ S, R u := by
  induction h with
  | start h => exact fun f hf => orig _ (h f hf)
  | @gate S G P u v a b _ hu hv ih =>
    have t := ih (fun c d x y hx hy he => gate c d x y
        (Set.mem_insert_of_mem _ hx) (Set.mem_insert_of_mem _ hy) (mem_insert_of_mem he))
      (fun x y hx hy => mul x y (Set.mem_insert_of_mem _ hx) (Set.mem_insert_of_mem _ hy))
    intro f hf
    rcases Set.mem_insert_iff.mp hf with rfl|hf
    · exact gate _ _ _ _ (Set.mem_insert_of_mem _ hu) (Set.mem_insert_of_mem _ hv)
        (mem_insert_self _ _) (t _ hu) (t _ hv)
    exact t _ hf
  | @mul S G P u v _ hu hv ha hb ih =>
    have t := ih (fun c d x y hx hy => gate c d x y
        (Set.mem_insert_of_mem _ hx) (Set.mem_insert_of_mem _ hy))
      (fun x y hx hy hw hz he => mul x y (Set.mem_insert_of_mem _ hx)
        (Set.mem_insert_of_mem _ hy) hw hz (mem_insert_of_mem he))
    intro f hf
    rcases Set.mem_insert_iff.mp hf with rfl|hf
    · exact mul _ _ (Set.mem_insert_of_mem _ hu) (Set.mem_insert_of_mem _ hv)
        ha hb (mem_insert_self _ _) (t _ hu) (t _ hv)
    exact t _ hf

def wires (load : V → Vec n ℚ) (s : Net n m p g) : Set Wire :=
  Set.range fun i x => s.run (load x) i

theorem history {load : V → Vec n ℚ} (hl : ∀ i, source (fun x => load x i))
    {s : Net n m p g} (st : s.strict load) :
    ∃ G P, History (wires load s) G P ∧ G.card ≤ g ∧ P.card ≤ p := by
  have cons {k} (f : Wire) (t : V → Vec k ℚ) :
      (Set.range fun i x => (Fin.cons (f x) (t x) : Vec (k+1) ℚ) i) =
        insert f (Set.range (fun i x => t x i)) := by
    ext w
    constructor
    · rintro ⟨i,rfl⟩
      cases i using Fin.cases with
      | zero => exact Set.mem_insert _ _
      | succ i => exact Set.mem_insert_of_mem _ ⟨i,rfl⟩
    intro hw
    rcases Set.mem_insert_iff.mp hw with rfl|⟨i,rfl⟩
    · exact ⟨0,rfl⟩
    exact ⟨i.succ,rfl⟩
  induction s with
  | start => exact ⟨_,_,.start (by rintro _ ⟨i,rfl⟩;exact hl i),le_rfl,le_rfl⟩
  | @mul m p g s i j ih =>
    obtain ⟨st,u,v⟩ := st
    obtain ⟨G,P,h,hg,hp⟩ := ih st
    rw [wires,show (fun i' x => (s.mul i j).run (load x) i') =
      (fun i' x => (Fin.cons (s.run (load x) i * s.run (load x) j)
         (s.run (load x)) : Vec (m+1) ℚ) i') from rfl,cons]
    exact ⟨_,_,h.mul ⟨i,rfl⟩ ⟨j,rfl⟩ u v,hg,(card_insert_le _ _).trans (by omega)⟩
  | @gate m p g s a i b j ih =>
    obtain ⟨G,P,h,hg,hp⟩ := ih st
    have weight (w : Weight) (x : ℚ) : w.act x = w.act 1 * x := by
      cases w <;> norm_num [Weight.act] <;> ring
    have eq : (fun i' x => (s.gate a i b j).run (load x) i') =
        (fun i' x => (Fin.cons (a.act 1 * s.run (load x) i + b.act 1 * s.run (load x) j)
          (s.run (load x)) : Vec (m+1) ℚ) i') := by
      funext i' x
      rw [Net.run]
      rw [weight a,weight b]
    rw [wires,eq,cons]
    exact ⟨_,_,h.gate (a.act 1) (b.act 1) ⟨i,rfl⟩ ⟨j,rfl⟩,
      (card_insert_le _ _).trans (by omega),hp⟩

def sphere (x : V) := pairing x x = 1

def Target (u : Wire) (i : Fin 9) :=
  ∃ a : ℚ, a ≠ 0 ∧ ∀ x, sphere x → u x = a * rotation x i

def Outputs (S : Set Wire) := ∀ i, ∃ u ∈ S, Target u i

theorem extract (a : UnitRotationAt F p g) :
    ∃ S G P, History S G P ∧ G.card ≤ g ∧ P.card ≤ p ∧ Outputs S := by
  obtain ⟨c,hs,he⟩ := a
  have src (i : Fin 5) : source (fun x => withOne x i) := by
    fin_cases i
    · exact .inl ⟨0,rfl⟩
    · exact .inl ⟨1,rfl⟩
    · exact .inl ⟨2,rfl⟩
    · exact .inl ⟨3,rfl⟩
    exact .inr rfl
  obtain ⟨G,P,h,hg,hp⟩ := history src (strict_descend (cast_input (F := F)) _ hs)
  refine ⟨_,_,_,h,hg,hp,fun i => ⟨_,⟨(c.ports i).2,rfl⟩,?_⟩⟩
  have out (x : V) (hx : sphere x) := congrFun (output_descend (cast_input (F := F))
    c x (he _ (cast_unit x hx))) i
  by_cases ht : (c.ports i).1 = true
  · refine ⟨-1,by decide,?_⟩
    intro x hx
    have e := out x hx
    simp [Program.run,signed,ht] at e
    simpa using neg_eq_iff_eq_neg.mp e
  exact ⟨1,by decide,fun x hx => by simpa [Program.run,signed,ht] using out x hx⟩

end QuaternionComplexity.Rot
