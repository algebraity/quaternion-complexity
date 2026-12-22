import QuaternionComplexity.Imag.Charts

/-! A branch chooses a product label meeting a test. Each alternative
removes the rejected label from the available set. Marked labels have
distinct witnesses, so after n choices every product is identified. -/
namespace QuaternionComplexity.Imag
open Finset

structure Config where
  left : Catalog
  right : Catalog
  out : Catalog
  exception : ℕ → ℕ → Bool := fun _ _ => false

variable {n : ℕ} {d : D n} {e : Reduced d} {P H R k i j : ℕ}

namespace Reduced

def Chosen (e : Reduced d) (R k : ℕ) :=
  ∃ I : Finset (Fin n), I.card + k = n ∧ Set.InjOn e.pair I ∧ ∀ i ∈ I, Bit R (e.pair i)

theorem begin_choices (e : Reduced d) : e.Chosen 0 n := ⟨∅,by simp⟩

theorem Chosen.take (h : e.Chosen R (k+1)) {t : Fin n} (hn : ¬Bit R (e.pair t)) :
    e.Chosen (R ||| 2^e.pair t) k := by
  obtain ⟨I,hI,inj,mem⟩ := h
  have fresh : t ∉ I := fun h => hn (mem t h)
  have diff (i) (hi : i ∈ I) : e.pair t ≠ e.pair i :=
    fun e => hn (e.symm ▸ mem _ hi)
  refine ⟨insert t I,by rw [card_insert_of_notMem fresh];omega,?_,?_⟩
  · intro i hi j hj he
    rcases mem_insert.mp hi with h₁|h₁ <;> rcases mem_insert.mp hj with h₂|h₂
    · exact h₁.trans h₂.symm
    · exact (diff _ h₂ (by rwa [h₁] at he)).elim
    · exact (diff _ h₁ (by rw [h₂] at he;exact he.symm)).elim
    exact inj h₁ h₂ he
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · simp
  exact bit_or.mpr (.inl (mem _ hi))

structure Complete (e : Reduced d) (R : ℕ) : Prop where
  inj : Function.Injective e.pair
  covers : e.CoversPairs R

theorem Chosen.done (h : e.Chosen R 0) : e.Complete R := by
  obtain ⟨I,hI,inj,mem⟩ := h
  have he := eq_univ_of_card I (by simpa using hI)
  subst I
  exact ⟨fun _ _ => inj (mem_univ _) (mem_univ _),fun i => mem _ (mem_univ _)⟩

end Reduced

/-- Positive results are the remaining certificate stream. A zero
result records rejection. No conclusion depends on running out of fuel. -/
def visit (step : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, H, _, data => if H = 0 then data else 0
  | k+1, H, P, data =>
    if H = 0 then data else
    let a := H.log2
    let rest := step a P data
    if rest = 0 then 0 else visit step k (dropBits H (2^a)) (dropBits P (2^a)) rest

theorem visit_sound {step : ℕ → ℕ → ℕ → ℕ} {fuel data : ℕ}
    (ok : visit step fuel H P data ≠ 0) (cover : e.CoversPairs P)
    (hit : ∃ i, Bit H (e.pair i)) :
    ∃ i M z, Bit H (e.pair i) ∧ e.CoversPairs M ∧ step (e.pair i) M z ≠ 0 := by
  induction fuel generalizing H P data with
  | zero =>
    obtain ⟨i,hi⟩ := hit
    exact (ok (by rw [visit,ite_eq_right hi.ne])).elim
  | succ k ih =>
    obtain ⟨t,ht⟩ := hit
    rw [visit,ite_eq_right ht.ne] at ok
    dsimp only at ok
    by_cases he : step H.log2 P data = 0
    · exact (ok (ite_eq_left he)).elim
    by_cases cap : ∃ i, e.pair i = H.log2
    · obtain ⟨i,hi⟩ := cap
      exact ⟨i,P,data,by rw [hi];exact Nat.testBit_log2 ht.ne,cover,by rwa [hi]⟩
    push Not at cap
    rw [ite_eq_right he] at ok
    have off (i) : ¬Bit (2^H.log2) (e.pair i) := fun e => cap i (bit_pow.mp e).symm
    obtain ⟨i,M,z,h,hM,hz⟩ := ih ok (fun i => bit_drop.mpr ⟨cover i,off i⟩)
      ⟨t,bit_drop.mpr ⟨ht,off t⟩⟩
    exact ⟨i,M,z,(bit_drop.mp h).1,hM,hz⟩

end QuaternionComplexity.Imag
