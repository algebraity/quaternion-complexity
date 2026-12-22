import QuaternionComplexity.Square.Gates

noncomputable section
namespace QuaternionComplexity.Sq
open MvPolynomial Finset
open scoped Classical

variable {m k : ℕ} {S : Set (Pol 4)} {G P : Finset (Pol 4)} {f u v : Pol 4}

theorem Coord.pure_zero (h : Coord u) (hu : lin u (axis 0) ≠ 0) (x : Vec 3 ℚ) :
    lin u (pureMap x) = 0 := by
  obtain ⟨i,c,hc⟩ := h
  simp [hc,axis,mul_ite] at hu
  rw [hc,← hu.1]
  exact mul_zero c

theorem sign_transfer (hu : Allowed f u) (hv : Allowed f v) (a : ℚ)
    (ha : 0 < a * (lin u (axis 0) * lin v (axis 0))) (x : Vec 3 ℚ) :
    0 ≤ a * (lin u (pureMap x) * lin v (pureMap x)) := by
  have hn := right_ne_zero_of_mul ha.ne'
  rcases hu with ⟨hu,_⟩|⟨b,hb⟩
  · simp [hu.pure_zero (left_ne_zero_of_mul hn)]
  rcases hv with ⟨hv,_⟩|⟨c,hc⟩
  · simp [hv.pure_zero (right_ne_zero_of_mul hn)]
  have eqn (y) : a * (lin u y * lin v y) = a*b*c * (lin f y * lin f y) := by
    rw [hb,hc,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  rw [eqn] at ha ⊢
  apply mul_nonneg _ (mul_self_nonneg _)
  by_contra! h
  exact ha.not_ge (mul_nonpos_of_nonpos_of_nonneg h.le (mul_self_nonneg _))

theorem real_nonpos (x : Vec 3 ℚ) : realPart (pureMap x) ≤ 0 := by
  have he : realPart (pureMap x) = -pairing x x := by
    simp [pureMap,pureQ,realPart,pairing,Fin.sum_univ_succ]
    ring
  rw [he,neg_nonpos]
  exact sum_nonneg (fun i _ => mul_self_nonneg _)

theorem Cover.positive (d : Cover P k) :
    ∃ i, 0 < d.coeff i * quad (d.term i).val (axis 0) := by
  by_contra! hn
  have he : realPart (axis 0) ≤ 0 := by
    rw [← d.eqn _ (test_axis 0)]
    exact sum_nonpos (fun i _ => hn i)
  norm_num [real_axis] at he

theorem Cover.four (d : Cover P k) (t : Ledger zeroOn m S G P)
    (h : ∀ u ∈ S, Allowed f u) : 4 ≤ k := by
  choose u hu v hv he using fun i => t.factor (d.term i).property
  obtain ⟨i,hi⟩ := d.positive
  rw [he i,quad_mul (t.cc (hu i)) (t.cc (hv i))] at hi
  let R := univ.erase i
  have rank : 3 ≤ Fintype.card R := by
    apply rank_of_joint_kernel (fun j : R => (first (u j.val)).comp pureMap)
    intro x hx
    apply definite
    apply le_antisymm (real_nonpos x)
    rw [← d.eqn _ (test_pure x), sum_eq_single i]
    · rw [he i,quad_mul (t.cc (hu i)) (t.cc (hv i))]
      exact sign_transfer (h _ (hu i)) (h _ (hv i)) _ hi x
    · intro j hj hne
      have hj' : lin (u j) (pureMap x) = 0 := hx ⟨j,mem_erase.mpr ⟨hne,hj⟩⟩
      rw [he j,quad_mul (t.cc (hu j)) (t.cc (hv j))]
      simp [hj']
    simp
  rw [Fintype.card_coe,show R = univ.erase i from rfl,card_erase_of_mem (mem_univ i),
    card_univ,Fintype.card_fin] at rank
  omega

theorem tradeoff (t : Ledger zeroOn m S G P) (h : Outputs S)
    (hg : G.card + m ≤ 4) : 7 ≤ P.card := by
  have hm := merges t h
  obtain ⟨e,he,hs⟩ := scaled_gate t h (by omega)
  have hcard : (G.erase e).card ≤ 1 := by rw [card_erase_of_mem he]; omega
  obtain ⟨f,hf⟩ := card_le_one_iff_subset_singleton.mp hcard
  have all := permitted (f := f) t hs (fun w hw => by
    by_cases hwe : w = e
    · exact .inl hwe
    exact .inr (mem_singleton.mp (hf (mem_erase.mpr ⟨hwe,hw⟩))))
  obtain ⟨k,hk,⟨d⟩⟩ := cover t h
  have := d.four t all
  omega

end QuaternionComplexity.Sq
