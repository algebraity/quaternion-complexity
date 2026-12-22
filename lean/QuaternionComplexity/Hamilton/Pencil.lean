import QuaternionComplexity.Hamilton.Slice

/-! A rational pencil argument. After setting aside one term with
output c, a dual vector to any remaining term can only map into the
two-plane spanned by K c p and K c q. A right space of dimension at
least three contains a nonzero functional killing that plane. Thus the
remaining evaluations cannot be a basis. No complexification is needed. -/
namespace QuaternionComplexity.H
noncomputable section
open Finset

variable {m b n : ℕ} {U : Fin m → V} {Y : Vec b ℚ →ₗ[ℚ] V} {d : Decomp n}
    {W : Finset (Fin n)}

theorem pencil_perp (U : Fin m → V) (Y : Vec b ℚ →ₗ[ℚ] V) (c : V)
    (hm : m ≤ 2) (hb : 3 ≤ b) :
    ∃ w ≠ 0, ∀ v : V, ∃ x ≠ 0, Flat U x ∧ pairing v x = 0 ∧ pairing (K c x) (Y w) = 0 := by
  obtain ⟨p,hp,ep⟩ := Flat.choose U (by omega)
  obtain ⟨q,hq,eq,hpq⟩ := Flat.more U hm p
  obtain ⟨w,hw,ew⟩ := exists_perp ![pull Y (K c p),pull Y (K c q)] (by simp; omega)
  have h₀ : pairing (K c p) (Y w) = 0 := (pull_apply Y _ _).symm.trans (ew 0)
  have h₁ : pairing (K c q) (Y w) = 0 := (pull_apply Y _ _).symm.trans (ew 1)
  refine ⟨w,hw,?_⟩
  intro v
  obtain ⟨a,ha,ea⟩ := exists_perp ![![pairing v p,pairing v q]] (n := 2) (by simp)
  refine ⟨a 0 • p + a 1 • q,?_,?_,?_,?_⟩
  · intro he
    have h := congrArg (pairing p) he
    simp only [pairing_add_right,pairing_smul_right,hpq,mul_zero,add_zero,pairing_zero] at h
    have az := (mul_eq_zero.mp h).resolve_right (pairing_self_ne hp)
    rw [az,zero_smul,zero_add] at he
    have ao := (smul_eq_zero.mp he).resolve_right hq
    apply ha
    funext i
    fin_cases i
    · exact az
    exact ao
  · intro i
    simp [pairing_add_right,ep i,eq i]
  · rw [pairing_add_right,pairing_smul_right,pairing_smul_right]
    simpa [pairing,Fin.sum_univ_succ,mul_comm] using ea 0
  simp [K_add,pairing_add_left,h₀,h₁]

theorem Block.pencil (h : Block d U Y W) (hy : Function.Injective Y)
    (hm : m ≤ 2) (hb : 3 ≤ b) : b+2 ≤ W.card := by
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < b) (h.lower hy (by omega)))
  obtain ⟨w,hw,hw'⟩ := pencil_perp U Y (d.c i) hm hb
  have hn : pull Y (Y w) ≠ 0 := by
    intro hz
    have e : pairing (Y w) (Y w) = 0 := by rw [← pull_apply,hz,zero_pairing]
    exact hw (hy ((pairing_self_zero _ e).trans Y.map_zero.symm))
  have excess : b < Fintype.card ↥(W.erase i) := by
    apply excess_of_single _ _ (h.reduced hy hm i) _ hn
    intro j y hy'
    obtain ⟨x,hx,hu,hj,hxw⟩ := hw' (d.a j.val)
    have zeros : ∀ k ∈ W, k ≠ i → pairing (d.a k) x = 0 ∨ pairing (d.b k) (Y y) = 0 := by
      intro k hk hki
      by_cases e : k = j.val
      · exact .inl (by rwa [e])
      right
      rw [← pull_apply]
      exact hy' ⟨k,mem_erase.mpr ⟨hki,hk⟩⟩ (fun he => e (congrArg Subtype.val he))
    obtain ⟨a,ha⟩ := h.one hu i zeros
    have hu' := congrArg (fun z => pairing z (Y w)) (undo x (Y y))
    simp only [ha,smul_K,pairing_smul_left,hxw,mul_zero] at hu'
    rw [pull_apply,pairing_comm]
    exact (mul_eq_zero.mp hu'.symm).resolve_left (pairing_self_ne hx)
  rw [Fintype.card_coe,card_erase_of_mem hi] at excess
  omega

theorem Block.three (h : Block d U Y W) (hy : Function.Injective Y)
    (hm : m ≤ 1) (hb : 3 ≤ b) : b+3 ≤ W.card := by
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < b) (h.lower hy (by omega)))
  have := (h.drop i).pencil hy (by omega) hb
  rw [card_erase_of_mem hi] at this
  omega

theorem Block.four (h : Block d U Y W) (hy : Function.Injective Y)
    (hm : m = 0) (hb : 3 ≤ b) : b+4 ≤ W.card := by
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < b) (h.lower hy (by omega)))
  have := (h.drop i).three hy (by omega) hb
  rw [card_erase_of_mem hi] at this
  omega

theorem rank (d : Decomp n) : 8 ≤ n := by
  have h : Block d ![] (LinearMap.id : V →ₗ[ℚ] V) univ :=
    fun _ _ _ i hi => False.elim (hi (mem_univ i))
  simpa using h.four Function.injective_id rfl (by decide)

end
end QuaternionComplexity.H
