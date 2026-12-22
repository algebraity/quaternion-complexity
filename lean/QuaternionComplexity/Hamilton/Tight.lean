import QuaternionComplexity.Hamilton.Capacity

/-! At a four-term slice all the other factors are bases. Undoing the
slice gives the cross-orthogonality relations for the two bases. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset

variable {n : ℕ} {d : Decomp n} {W : Finset (Fin n)} {x : V} {s t : Fin n}

structure Tight (d : Decomp n) (x : V) (W : Finset (Fin n)) : Prop where
  ne : x ≠ 0
  card : W.card = 4
  off : ∀ i ∉ W, pairing (d.a i) x = 0

theorem Tight.dual (h : Tight d x W) (ht : t ∈ W) :
    ∃ y ≠ 0, (∀ i ∈ W, i ≠ t → pairing (d.b i) y = 0) ∧
      K x y = (pairing (d.a t) x * pairing (d.b t) y) • d.c t := by
  obtain ⟨y,hy,he⟩ := exists_perp (fun i : ↥(W.erase t) => d.b i.val) (by
    rw [Fintype.card_coe,card_erase_of_mem ht,h.card]; decide)
  have eq (i) (hi : i ∈ W) (hit : i ≠ t) : pairing (d.b i) y = 0 :=
    he ⟨i,mem_erase.mpr ⟨hit,hi⟩⟩
  refine ⟨y,hy,eq,?_⟩
  funext k
  rw [← d.eval,sum_eq_single t]
  · rfl
  · intro i _ hit
    by_cases hi : i ∈ W
    · simp [eq _ hi hit]
    simp [h.off i hi]
  simp

theorem Tight.active (h : Tight d x W) (ht : t ∈ W) :
    pairing (d.a t) x ≠ 0 ∧ d.b t ≠ 0 ∧ d.c t ≠ 0 := by
  obtain ⟨y,hy,_,he⟩ := h.dual ht
  have nz : K x y ≠ 0 := fun e => hy (cancel h.ne e)
  exact ⟨fun e => nz (by rw [he,e,zero_mul,zero_smul]),
    fun e => nz (by rw [he,e,zero_pairing,mul_zero,zero_smul]),
    fun e => nz (by rw [he,e,smul_zero])⟩

theorem Tight.orthogonal (h : Tight d x W) (hs : s ∈ W) (ht : t ∈ W) (ne : s ≠ t) :
    pairing (K (d.b s) (d.c t)) x = 0 := by
  obtain ⟨y,hy,off,he⟩ := h.dual ht
  have nz : pairing (d.a t) x * pairing (d.b t) y ≠ 0 := by
    intro hz
    exact hy (cancel h.ne (by rw [he,hz,zero_smul]))
  have hh := congrArg (fun z => pairing z (d.b s)) (undo x y)
  simp only [he,smul_K,pairing_smul_left,pairing_comm y,off _ hs ne,mul_zero] at hh
  rw [cyclic]
  exact (mul_eq_zero.mp hh).resolve_left nz

theorem Tight.diagonal (h : Tight d x W) (ht : t ∈ W) :
    pairing (d.a t) x * pairing (K (d.b t) (d.c t)) x = pairing x x := by
  obtain ⟨y,hy,_,he⟩ := h.dual ht
  have nz : pairing (d.b t) y ≠ 0 :=
    fun hz => hy (cancel h.ne (by rw [he,hz,mul_zero,zero_smul]))
  have hh := congrArg (fun z => pairing z (d.b t)) (undo x y)
  simp only [he,smul_K,pairing_smul_left,pairing_comm y] at hh
  apply mul_right_cancel₀ nz
  rw [cyclic,← hh]
  ring

theorem Tight.indep (h : Tight d x W) (hs : s ∈ W) (ht : t ∈ W) (ne : s ≠ t) :
    (∀ c : ℚ, d.b t ≠ c • d.b s) ∧ (∀ c : ℚ, d.c t ≠ c • d.c s) := by
  have e := h.diagonal ht
  constructor
  · intro c he
    rw [he,smul_K,pairing_smul_left,h.orthogonal hs ht ne,mul_zero,mul_zero] at e
    exact pairing_self_ne h.ne e.symm
  intro c he
  rw [he,K_smul,pairing_smul_left,h.orthogonal ht hs ne.symm,mul_zero,mul_zero] at e
  exact pairing_self_ne h.ne e.symm

end QuaternionComplexity.H
