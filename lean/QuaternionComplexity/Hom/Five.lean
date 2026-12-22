import QuaternionComplexity.Hom.Pool
import QuaternionComplexity.Hom.Normals
import QuaternionComplexity.Norm

/-! At nine products the linear coefficients require at least
five non-coordinate representatives. Use positivity over the rationals
before dropping the distinction between coincident labels. -/
noncomputable section
namespace QuaternionComplexity.Hom
open Imag Finset
open scoped Classical

variable {S : Set Signal} {G P E : Finset Signal} {z x y : W} {u v : Signal}

theorem Run.vanish (h : Run S G P) (p : ∀ u ∈ P, pairing z (D u) = 0) :
    ∀ w ∈ S, pairing z (D w) = 0 := by
  induction h with
  | start =>
    rintro _ ⟨i,rfl⟩
    rw [(input_eq i).2,pairing_zero]
  | gate h hu hv ha hb ih =>
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl|hw
    · obtain ⟨_,_,a⟩ := Mod3.scale ha
      obtain ⟨_,_,b⟩ := Mod3.scale hb
      rw [D_mix (h.reds hu) (h.reds hv) a b]
      change innerLin z _ = 0
      rw [map_add,map_smul,map_smul,innerLin_apply,innerLin_apply,ih p _ hu,ih p _ hv]
      simp
    exact ih p _ hw
  | mul _ _ _ ih =>
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl|hw
    · exact p _ (mem_insert_self ..)
    exact ih (fun v hv => p _ (mem_insert_of_mem hv)) _ hw

theorem present (h : Run S G P) (o : Outputs S)
    (test : ∃ j, pairing z (diag (target (corner j))) ≠ 0) :
    ∃ u ∈ S, ∃ v ∈ S, times u v ∈ P ∧ pairing z (plain (L u) (L v)) ≠ 0 := by
  obtain ⟨j,hj⟩ := test
  obtain ⟨w,hw,t⟩ := o (corner j)
  by_contra! e
  have all (q) (hq : q ∈ P) : pairing z (D q) = 0 := by
    obtain ⟨_,hu,_,hv,rfl⟩ := h.factor hq
    rw [D_mul (h.reds hu) (h.reds hv)]
    exact e _ hu _ hv hq
  obtain ⟨a,ha,he⟩ := same_label (.inr rfl) t.diag
  have k := h.vanish all _ hw
  rw [he,pairing_smul_right] at k
  exact mul_ne_zero ha hj k

theorem plain_zero (hx : label x ∈ axes) (ho : pairing x y = 0) : plain x y = 0 := by
  obtain ⟨i,c,rfl⟩ := axis_form x hx
  rw [pairing_smul_left,axis_pairing] at ho
  funext j
  by_cases he : i = j
  · subst j;simpa [plain,axis] using ho
  simp [plain,axis,he]

theorem Enough.different (r : Enough E G) (small : E.card ≤ 4) (many : 9 ≤ (lineSet G).card)
    (h : Run S G P) (hu : u ∈ S) (hv : v ∈ S) (ht : tr (times u v) = 0)
    (hn : pairing z (plain (L u) (L v)) ≠ 0) : label (L u) ≠ label (L v) := by
  have ho := trace_zero (h.reds hu) (h.reds hv) ht
  have nu : idL u ∉ axes := by
    intro ha;exact hn (by rw [plain_zero ha ho,pairing_zero])
  intro e
  obtain ⟨f,hf,ef,a,ea⟩ := r.cover h hu nu
  obtain ⟨g,hg,eg,b,eb⟩ := r.cover h hv (by rw [idL,← e];exact nu)
  have eq := r.inj small many hf hg (ef.symm.trans (e.trans eg))
  subst g
  rw [tr_times,ea,eb,pairing_smul_left,pairing_smul_right] at ht
  have zero : u.1 = 0 ∨ v.1 = 0 := by
    rcases mul_eq_zero.mp ht with t|t
    · left;rw [ea,t,zero_smul]
    rcases mul_eq_zero.mp t with t|t
    · right;rw [eb,t,zero_smul]
    left;rw [ea,pairing_self_zero _ t,smul_zero]
  apply nu
  rw [idL]
  rcases zero with t|t
  · rw [L_zero t];exact zero_in
  rw [e,L_zero t]
  exact zero_in

theorem five (h : Run S G P) (o : Outputs S) (hp : P.card ≤ 9) (r : Enough E G) :
    5 ≤ E.card := by
  by_contra! k
  have small : E.card ≤ 4 := by omega
  have no {C : Catalog} {s} (pass : failures C s 13 = 0) (cover : ∃ i < C.size,
      ∀ a ∈ lineSet G, Bit (C.col a) i) (side : s = true ∨ 9 ≤ (lineSet G).card) : False := by
    obtain ⟨i,hi,record⟩ := cover
    obtain ⟨z,hz,ann⟩ := find_normal hi pass
    obtain ⟨u,hu,v,hv,hm,hn⟩ := present h o hz
    have ht := traceless h o hp hm
    exact hn (ann _ _ (record _ (h.known hu)) (record _ (h.known hv))
      (side.imp_right fun many => r.different small many h hu hv ht hn)
      (trace_zero (h.reds hu) (h.reds hv) ht))
  rcases lt_or_ge (lineSet G).card 9 with lo|hi
  · exact no pass3 (h.lines.cover covers43 (by decide +kernel) (by omega)) (.inl rfl)
  have := r.card
  exact no pass4 (h.lines.cover covers44 (by decide +kernel) (by omega)) (.inr hi)

end QuaternionComplexity.Hom
