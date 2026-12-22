import QuaternionComplexity.Ledger

/-! Reverse traversal of a set of requested values. On the chosen test
inputs only merges can increase the number of still-needed wires. -/
noncomputable section
namespace QuaternionComplexity
open MvPolynomial Finset
open scoped Classical
variable {n m : ℕ} {S : Set (Pol n)} {G P : Finset (Pol n)}
    {u v w : Pol n} {z : Pol n → Prop} {test : Vec n ℚ → Prop}

def Vanish (T : Finset (Pol n)) (x : Vec n ℚ) : Prop := ∀ w ∈ T, quad w x = 0
def Killed (test : Vec n ℚ → Prop) (w : Pol n) := ∀ x, test x → quad w x = 0

def Cone (test : Vec n ℚ → Prop) (m : ℕ) (S : Set (Pol n)) (P : Finset (Pol n)) : Prop :=
  ∀ T : Finset (Pol n), (∀ w ∈ T, w ∈ S) →
    ∃ L ⊆ P, L.card ≤ m + T.card ∧
      ∀ x, test x → Vanish L x → Vanish T x

theorem Cone.step (h : Cone test m S P) (U : Finset (Pol n))
    (hs : ∀ t ∈ U, t ∈ S) (hc : U.card ≤ k+1)
    (he : ∀ x, test x → Vanish U x → quad w x = 0) :
    Cone test (m+k) (insert w S) P := by
  intro T ht
  by_cases hw : w ∈ T
  · let R := T.erase w ∪ U
    have hr : ∀ t ∈ R, t ∈ S := by
      intro t h'
      rcases mem_union.mp h' with h'|h'
      · obtain ⟨hne,hm⟩ := mem_erase.mp h'
        exact (Set.mem_insert_iff.mp (ht t hm)).resolve_left hne
      exact hs t h'
    obtain ⟨L,hL,hc',hz⟩ := h R hr
    refine ⟨L,hL,?_,?_⟩
    · have hb : R.card ≤ (T.erase w).card + U.card := card_union_le _ _
      have := card_erase_add_one hw
      omega
    intro x hx hv t hmem
    have hzero := hz x hx hv
    by_cases e : t = w
    · subst t
      exact he x hx (fun i hi => hzero i (mem_union_right _ hi))
    exact hzero t (mem_union_left _ (mem_erase.mpr ⟨e,hmem⟩))
  obtain ⟨L,hL,hc',hz⟩ := h T (by
    intro t ht'
    exact (Set.mem_insert_iff.mp (ht t ht')).resolve_left (by rintro rfl; contradiction))
  exact ⟨L,hL,by omega,hz⟩

theorem Ledger.cone (t : Ledger z m S G P) (hk : ∀ w, z w → Killed test w) :
    Cone test m S P := by
  induction t with
  | start =>
    intro T ht
    refine ⟨∅,Subset.rfl,by simp,?_⟩
    intro x _ _ w hw
    obtain ⟨i,rfl⟩ := ht w hw
    simp
  | @gate m S G P u v a b _ hu hv hfree ih =>
    rcases hfree with h|h|h
    · refine ih.step (k := 0) {v} (by simpa using hv) (by simp) ?_
      intro x hx h₀
      simp [mix, hk _ h x hx,h₀ v (by simp)]
    · refine ih.step (k := 0) {u} (by simpa using hu) (by simp) ?_
      intro x hx h₀
      simp [mix, hk _ h x hx,h₀ u (by simp)]
    · exact ih.step (k := 0) ∅ (by simp) (by simp) (fun x hx _ => hk _ h x hx)
  | @merge m S G P u v a b _ hu hv _ _ _ ih =>
    refine ih.step (k := 1) {u,v} (by simp [hu,hv]) (card_le_two) ?_
    intro x _ h₀
    simp [mix,h₀ u (by simp), h₀ v (by simp)]
  | @mul m S G P u v _ _ _ ih =>
    intro T ht
    by_cases hw : u*v ∈ T
    · obtain ⟨L,hL,hc,hz⟩ := ih (T.erase (u*v)) (by
        intro t ht'
        obtain ⟨hne,hm⟩ := mem_erase.mp ht'
        exact (Set.mem_insert_iff.mp (ht t hm)).resolve_left hne)
      refine ⟨insert (u*v) L,insert_subset_insert _ hL,?_,?_⟩
      · have := card_erase_add_one hw
        have := card_insert_le (u*v) L
        omega
      intro x hx h₀ t hmem
      by_cases he : t = u*v
      · exact h₀ t (mem_insert.mpr (.inl he))
      exact hz x hx (fun i hi => h₀ i (mem_insert_of_mem hi)) t (mem_erase.mpr ⟨he,hmem⟩)
    obtain ⟨L,hL,hc,hz⟩ := ih T (by
      intro t ht'
      exact (Set.mem_insert_iff.mp (ht t ht')).resolve_left (by rintro rfl; contradiction))
    exact ⟨L,hL.trans (subset_insert _ _),hc,hz⟩

theorem Ledger.leaves (t : Ledger z m S G P) (hk : ∀ w, z w → Killed test w)
    (hw : Out S w) :
    ∃ L ⊆ P, L.card ≤ m + 1 ∧ ∀ x, test x → Vanish L x → quad w x = 0 := by
  have e (v : Pol n) (hv : v ∈ S) :
      ∃ L ⊆ P, L.card ≤ m + 1 ∧ ∀ x, test x → Vanish L x → quad v x = 0 := by
    obtain ⟨L,hL,hc,hz⟩ := t.cone hk {v} (by simpa using hv)
    exact ⟨L,hL,by simpa using hc,fun x hx h => hz x hx h v (by simp)⟩
  rcases hw with h|h
  · exact e w h
  obtain ⟨L,hL,hc,hz⟩ := e _ h
  exact ⟨L,hL,hc,fun x hx h => by simpa using hz x hx h⟩

/-- The quadratic part of each product has a linear factor. -/
theorem Ledger.left_factors (t : Ledger z m S G P) {L : Finset (Pol n)} (hl : L ⊆ P) :
    ∃ f : L → Form n, ∀ x, (∀ w, f w x = 0) → Vanish L x := by
  choose u hu v hv he using fun i : L => t.factor (hl i.property)
  refine ⟨fun i => first (u i),?_⟩
  intro x hx w hw
  let i : L := ⟨w,hw⟩
  change quad i.val x = 0
  rw [he i,quad_mul (t.cc (hu i)) (t.cc (hv i))]
  exact mul_eq_zero_of_left (hx i) _

/-- On a subspace where an output is definite there have to be at
least as many leaves as dimensions. No matrix inertia library is needed. -/
theorem Ledger.definite {k : ℕ} (t : Ledger z m S G P)
    (U : Vec k ℚ →ₗ[ℚ] Vec n ℚ) (hz : ∀ r, z r → ∀ x, quad r (U x) = 0)
    (hw : Out S w) (hdef : ∀ x, quad w (U x) = 0 → x = 0) :
    k ≤ P.card ∧ k ≤ m + 1 := by
  obtain ⟨L,hL,hc,hv⟩ := t.leaves (test := fun y => y ∈ Set.range U)
    (fun r hr y hy => by obtain ⟨x,rfl⟩ := hy; exact hz r hr x) hw
  obtain ⟨f,hf⟩ := t.left_factors hL
  have hk : k ≤ L.card := by
    suffices k ≤ Fintype.card L by simpa using this
    apply rank_of_joint_kernel (fun i => (f i).comp U)
    intro x hx
    exact hdef x (hv _ ⟨x,rfl⟩ (hf _ hx))
  exact ⟨hk.trans (card_le_card hL),hk.trans hc⟩

end QuaternionComplexity
