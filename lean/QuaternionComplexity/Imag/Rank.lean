import QuaternionComplexity.Hamilton.Pencil
import QuaternionComplexity.Cross.Plane

/-! The three-dimensional pure subspace of the quaternion algebra.
A plane of pure inputs still gives a five-term pencil. -/
noncomputable section
namespace QuaternionComplexity.Imag
open Finset

abbrev V := Vec 3 ℚ
abbrev D (n : ℕ) := Formula (imagProduct (F := ℚ)) n

def pure : V →ₗ[ℚ] H.V where
  toFun := pureQ
  map_add' x y := by funext i; fin_cases i <;> simp [pureQ]
  map_smul' a x := by funext i; fin_cases i <;> simp [pureQ]

theorem pure_im {x : H.V} (h : x 0 = 0) : pure (im x) = x := by
  funext i; fin_cases i <;> simp [pure,pureQ,im,h]

theorem pure_pair (x y : V) : pairing (pure x) (pure y) = pairing x y := by
  simp [pure,pairing,pureQ,Fin.sum_univ_succ]

theorem pure_ne {x : V} (h : x ≠ 0) : pure x ≠ 0 := by
  intro he
  exact pairing_self_ne h (by rw [← pure_pair,he,zero_pairing])

theorem mul_ne {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) : imagProduct x y ≠ 0 := by
  intro e
  exact pure_ne hy (H.cancel (pure_ne hx) (show H.bar (imagProduct x y) = 0 by rw [e,map_zero]))

variable {n l r q : ℕ} (d : D n)

def rev : D n where
  a := d.b
  b := d.a
  c i := H.bar (d.c i)
  eval x y k := by
    have e := d.tri y x (H.bar (axis k))
    have h : H.bar (imagProduct y x) = imagProduct x y := by
      funext i; fin_cases i <;> simp [H.bar,conjQ,imagProduct,hamilton,pureQ] <;> ring
    simp only [← H.bar_adj,pairing_axis,h] at e
    rw [← e]
    exact sum_congr rfl (fun _ _ => by rw [mul_comm (pairing _ x)])

theorem rev_stages {d : D n} (s : Stages d l r q) : Stages (rev d) r l q :=
  ⟨s.right,s.left,s.output.transport H.bar H.bar_axis⟩

theorem slice {x : V} (hx : x ≠ 0) (S : Finset (Fin n))
    (hs : ∀ i ∉ S, pairing (d.a i) x = 0) : 3 ≤ S.card := by
  suffices 3 ≤ Fintype.card ↥S by simpa
  apply rank_of_pairings (fun t : ↥S => d.b t.val)
  intro y hy
  by_contra hn
  apply mul_ne hx hn
  apply d.vanish
  intro t
  by_cases h : t ∈ S
  · exact .inr (hy ⟨t,h⟩)
  exact .inl (hs t h)

theorem pencil (u : V) (S : Finset (Fin n))
    (hs : ∀ x, pairing u x = 0 → ∀ i ∉ S, pairing (d.a i) x = 0) : 5 ≤ S.card := by
  obtain ⟨x,hx,hux,_⟩ := Cross.perp₂ u u
  have h3 := slice d hx S (hs x hux)
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨w,hw,ha⟩ := H.pencil_perp ![axis 0,pure u] pure (H.bar (d.c i)) (by decide) (by decide)
  have excess : 3 < Fintype.card ↥(S.erase i) := by
    apply excess_of_single (fun t : ↥(S.erase i) => d.b t.val) w _ _ hw
    · intro y hy
      obtain ⟨z,hz,huz,iz⟩ := Cross.perp₂ u (d.a i)
      by_contra hn
      apply mul_ne hz hn
      apply d.vanish
      intro t
      by_cases ht : t ∈ S
      · by_cases he : t = i
        · exact .inl (by rwa [he])
        exact .inr (hy ⟨t,mem_erase.mpr ⟨he,ht⟩⟩)
      exact .inl (hs _ huz _ ht)
    intro j y hy
    obtain ⟨z,hz,perp,aj,pw⟩ := ha (pure (d.a j.val))
    have pz := pure_im (show z 0 = 0 from (axis_pairing _ _).symm.trans (perp 0))
    have uz : pairing u (im z) = 0 := by rw [← pure_pair,pz]; exact perp 1
    rw [← pz,pure_pair] at aj
    let c := pairing (d.a i) (im z) * pairing (d.b i) y
    have eq : imagProduct (im z) y = c • d.c i := by
      funext k
      rw [← d.eval,sum_eq_single i]
      · rfl
      · intro t _ ne
        by_cases h : t ∈ S
        · by_cases ht : t = j.val
          · simp [ht,aj]
          have e := hy ⟨t,mem_erase.mpr ⟨ne,h⟩⟩ (fun e => ht (congrArg Subtype.val e))
          change pairing (d.b t) y = 0 at e
          simp [e]
        simp [hs _ uz _ h]
      simp
    have he : H.K z (pure y) = c • H.bar (d.c i) := by
      rw [← pz]
      exact (congrArg H.bar eq).trans (map_smul _ _ _)
    have ee := congrArg (fun a => pairing a (pure w)) (H.undo z (pure y))
    simp only [he,H.smul_K,pairing_smul_left,pw,mul_zero,pure_pair] at ee
    rw [pairing_comm]
    exact (mul_eq_zero.mp ee.symm).resolve_left (pairing_self_ne hz)
  rw [Fintype.card_coe,card_erase_of_mem hi] at excess
  omega

theorem ray (v : V) (S : Finset (Fin n)) (hs : ∀ i ∈ S, ∃ c : ℚ, d.a i = c • v) :
    S.card + 5 ≤ n := by
  have h := pencil d v Sᶜ (fun x hx i hi => by
    obtain ⟨c,hc⟩ := hs i (by simpa using hi)
    rw [hc,pairing_smul_left,hx,mul_zero])
  rw [card_compl,Fintype.card_fin] at h
  have := S.card_le_univ
  simp at this
  omega

include d in
theorem rank : 6 ≤ n := by
  have h := ray d 0 ∅ (by simp)
  simp at h
  let i : Fin n := ⟨0,by omega⟩
  have := ray d (d.a i) {i} (by simp;exact ⟨1,by simp⟩)
  simpa using this

theorem separate (hn : n = 6) : Separate d.a := by
  intro i j c he
  by_contra hi
  have := ray d (d.a j) {i,j} (by
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact ⟨c,he⟩
    exact ⟨1,by rw [mem_singleton.mp ht,one_smul]⟩)
  rw [card_pair hi] at this
  omega

end QuaternionComplexity.Imag
