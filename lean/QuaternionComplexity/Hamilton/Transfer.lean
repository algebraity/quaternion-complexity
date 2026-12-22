import QuaternionComplexity.Hamilton.Planes

/-! If two right translates of one two-plane meet in a nonzero vector
then the translates coincide. Polarizing the inverse law proves the
needed direction without a choice of orthonormal basis. -/
noncomputable section
namespace QuaternionComplexity.H

variable {p q u v x y z : V}

theorem cross_undo (p q y : V) :
    K (K p y) q + K (K q y) p = (2 * pairing p q) • y := by
  have h := undo (p+q) y
  rw [add_K,add_K,K_add,K_add,undo,undo,pairing_add_left,pairing_add_right,
    pairing_add_right,pairing_comm q p] at h
  rw [two_mul,add_smul]
  rw [add_smul,add_smul,add_smul] at h
  apply add_left_cancel (a := pairing p p • y)
  apply add_right_cancel (b := pairing q q • y)
  simpa only [add_assoc] using h

theorem transfer (hu : Plane p q u) (hu' : u ≠ 0) (hv : Plane p q v)
    (he : K u x = K v y) (hp : pairing (K p y) z = 0) (hq : pairing (K q y) z = 0) :
    pairing (K p x) z = 0 := by
  have mixed : pairing (K p (K (K p y) q)) z = 0 := by
    have hh := congrArg (fun w => pairing (K p w) z) (cross_undo p q y)
    simpa only [K_add,pairing_add_left,K_smul,undo',pairing_smul_left,hp,hq,
      mul_zero,add_zero] using hh
  have zero : pairing (K p (K (K v y) u)) z = 0 := by
    obtain ⟨a,b,h₁⟩ := hu
    obtain ⟨c,e,h₂⟩ := hv
    rw [h₁,h₂]
    simp only [add_K,K_add,K_smul,smul_K,pairing_add_left,pairing_smul_left,
      undo,undo',mixed,hp,hq,mul_zero,add_zero]
  rw [← he,undo,K_smul,pairing_smul_left] at zero
  exact (mul_eq_zero.mp zero).resolve_left (pairing_self_ne hu')

/-- The two columns of a fixed rank-two correction. At two independent
parameters its induced two-by-two matrix is a nonzero scalar matrix. -/
structure ScalarSlice (p q r s x : V) : Prop where
  off₁ : pairing (K p x) s = 0
  off₂ : pairing (K q x) r = 0
  diag : pairing (K p x) r = pairing (K q x) s
  ne : pairing (K p x) r ≠ 0

theorem ScalarSlice.indep {r s : V} (h : ScalarSlice p q r s x) :
    Independent p q ∧ Independent r s := by
  have hne : pairing (K q x) s ≠ 0 := by rw [← h.diag]; exact h.ne
  constructor
  · apply Independent.of_ne
    · intro e; exact h.ne (by rw [e,zero_K,zero_pairing])
    intro a he
    exact hne (by rw [he,smul_K,pairing_smul_left,h.off₁,mul_zero])
  apply Independent.of_ne
  · intro e; exact h.ne (by rw [e,pairing_zero])
  intro a he
  exact hne (by rw [he,pairing_smul_right,h.off₂,mul_zero])

variable {r s : V}

theorem ScalarSlice.kernel (h : ScalarSlice p q r s x) (h' : ScalarSlice p q r s y)
    (hxy : Independent x y) :
    ∃ w, w ≠ 0 ∧ pairing (K p w) r = 0 ∧ pairing (K p w) s = 0 ∧
      pairing (K q w) r = 0 ∧ pairing (K q w) s = 0 := by
  refine ⟨pairing (K p y) r • x + -pairing (K p x) r • y,?_,?_⟩
  · exact fun he => h'.ne (hxy _ _ he).1
  simp only [K_add,K_smul,pairing_add_left,pairing_smul_left,h.off₁,h.off₂,h'.off₁,
    h'.off₂,← h.diag,← h'.diag,mul_zero,add_zero]
  exact ⟨by ring,trivial,trivial,by ring⟩

def correction (p q r s v : V) := pairing r v • p + pairing s v • q

/-- Rational version of the singular-parameter lemma for a rank-two
correction. The parameters lie in the hyperplane normal to K s p. -/
theorem ScalarSlice.singular (h : ScalarSlice p q r s x) (h' : ScalarSlice p q r s y)
    (hxy : Independent x y) {a : ℚ} {v : V} (hv : v ≠ 0)
    (he : K z v = a • correction p q r s v) : pairing (K s p) z = 0 := by
  by_cases hz : z = 0
  · simp [hz]
  obtain ⟨w,hw,wp,wps,wq,wqs⟩ := h.kernel h' hxy
  let u := K z v
  have hu : u ≠ 0 := fun e => hv (cancel hz e)
  have hp : Plane p q u := ⟨a * pairing r v,a * pairing s v,by
    rw [mul_smul,mul_smul,← smul_add]; exact he⟩
  let t := pairing z z / (pairing (K p x) r * a)
  have ha : a ≠ 0 := fun e => hu (he.trans (by rw [e,zero_smul]))
  have e : t * (pairing (K p x) r * a) = pairing z z :=
    div_mul_cancel₀ _ (mul_ne_zero h.ne ha)
  have hr : pairing r (K u x) = (pairing (K p x) r * a) * pairing r v := by
    rw [pairing_comm]
    unfold u
    rw [he,correction,smul_K,add_K,smul_K,smul_K,pairing_smul_left,pairing_add_left,
      pairing_smul_left,pairing_smul_left,h.off₂]
    ring
  have hs : pairing s (K u x) = (pairing (K p x) r * a) * pairing s v := by
    rw [pairing_comm]
    unfold u
    rw [he,correction,smul_K,add_K,smul_K,smul_K,pairing_smul_left,pairing_add_left,
      pairing_smul_left,pairing_smul_left,h.off₁,← h.diag]
    ring
  let z' := z + (-t) • x
  have ee : K u z' = pairing z z • v + (-t) • K u x := by
    unfold z' u
    rw [K_add,K_smul,undo]
  have ep : Plane (K p w) (K q w) (K u z') := by
    apply span_perp (h.indep.1.mulRight hw) h.indep.2 wp wps wq wqs
    · rw [ee,pairing_add_right,pairing_smul_right,pairing_smul_right,hr,← mul_assoc,neg_mul,e]
      ring
    rw [ee,pairing_add_right,pairing_smul_right,pairing_smul_right,hs,← mul_assoc,neg_mul,e]
    ring
  obtain ⟨b,c,hbc⟩ := ep
  have ev : K u z' = K (b • p + c • q) w := by rw [add_K,smul_K,smul_K,hbc]
  have ht := transfer hp hu ⟨b,c,rfl⟩ ev wps wqs
  rw [cyclic]
  simpa only [z',K_add,K_smul,pairing_add_left,pairing_smul_left,h.off₁,mul_zero,add_zero] using ht

end QuaternionComplexity.H
