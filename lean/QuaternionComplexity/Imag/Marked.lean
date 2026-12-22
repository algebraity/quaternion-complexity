import QuaternionComplexity.Imag.Lift
import QuaternionComplexity.Imag.Terminal

/-! Reorder seven marked products according to a certificate. Each
test singles out one term and forces its third direction. -/
namespace QuaternionComplexity.Imag

abbrev Order := Equiv.Perm (Fin 7)

structure Mark where
  pair : ℕ
  col : ℕ
  test : ℕ

abbrev Marks := Fin 7 → Mark

def Mark.valid (x : Mark) (R : ℕ) :=
  (packedProbe x.test).result ≠ 0 ∧ (packedProbe x.test).result = x.col ∧
    (packedProbe x.test).nonzero &&& R = 2^x.pair

instance (x : Mark) (R : ℕ) : Decidable (x.valid R) := by unfold Mark.valid;infer_instance

def Certified (R : ℕ) (f : Marks) :=
  (∀ i, (f i).valid R) ∧ (∀ i j, (f i).pair = (f j).pair → i = j)

instance (R : ℕ) (f : Marks) : Decidable (Certified R f) := by unfold Certified;infer_instance

variable {R m g : ℕ} {d : D 7} {e : Reduced d} {f : Marks}

def first (f : Marks) (i : Fin 7) := (f i).pair / 14
def second (f : Marks) (i : Fin 7) := (f i).pair % 14
def third (f : Marks) (i : Fin 7) := (f i).col

theorem Certified.order (h : Certified R f) (c : e.Complete R) :
    ∃ σ : Order, (∀ i, label (e.a (σ i)) = first f i) ∧
      (∀ i, label (e.b (σ i)) = second f i) ∧ (∀ i, label (e.c (σ i)) = third f i) := by
  have step (i) : ∃ t, e.pair t = (f i).pair ∧ label (e.c t) = (f i).col := by
    obtain ⟨ne,he,hit⟩ := h.1 i
    obtain ⟨t,ht,hc⟩ := c.forced ne hit
    exact ⟨_,ht,hc.symm.trans he⟩
  choose s hs hc using step
  have inj : Function.Injective s := fun i j h' => h.2 i j (by rw [← hs,← hs,h'])
  let σ := Equiv.ofBijective s ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
  refine ⟨σ,?_,?_,hc⟩
  · intro i
    rw [← e.left_label,first,← hs]
    rfl
  intro i
  rw [← e.right_label,second,← hs]
  rfl

def DistinctMix (m : ℕ) (a : Fin 7 → ℕ) (i j k : Fin m) :=
  i ≠ k ∧ j ≠ k ∧ pt m (a 3) i ≠ 0 ∧ pt m (a 3) k ≠ 0 ∧
    pt m (a 4) i = 0 ∧ pt m (a 4) j ≠ 0 ∧ pt m (a 4) k ≠ 0

instance (a : Fin 7 → ℕ) (i j k : Fin m) : Decidable (DistinctMix m a i j k) := by
  unfold DistinctMix;infer_instance

theorem lift_support {A : Fin 7 → Vec m ℚ} {B : Fin 7 → Vec m K} {σ : Order}
    {a : Fin 7 → ℕ} {i j k : Fin m} (sm : Small m) (s : Supply A g) (hg : g ≤ 2)
    (r : ∀ i, Reduce (A i) (B i)) (c : ∀ t, label (B (σ t)) = a t)
    (mix : DistinctMix m a i j k) (t l) (off : pt m (a t) l = 0) : A (σ t) l = 0 := by
  have eq (t l) : B (σ t) l = 0 ↔ pt m (a t) l = 0 := by
    obtain ⟨u,hu,h⟩ := canon_smul sm (B (σ t))
    rw [c] at h
    rw [h,Pi.smul_apply,smul_eq_mul,mul_eq_zero,or_iff_right hu]
  obtain ⟨ik,jk,h₁,h₂,h₃,h₄,h₅⟩ := mix
  have p : Mixed (B (σ 3)) :=
    ⟨i,k,ik,(eq 3 i).not.mpr h₁,(eq 3 k).not.mpr h₂⟩
  have q : Mixed (B (σ 4)) :=
    ⟨j,k,jk,(eq 4 j).not.mpr h₄,(eq 4 k).not.mpr h₅⟩
  exact (solid s hg r p q ⟨i,(eq 3 i).not.mpr h₁,(eq 4 i).mpr h₃⟩ (σ t) l).mpr ((eq t l).mpr off)

end QuaternionComplexity.Imag
