import QuaternionComplexity.Hamilton.Tight

/-! Elementary geometry of two-planes in the rational quaternion space. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset

def Independent (p q : V) := ∀ a b : ℚ, a • p + b • q = 0 → a = 0 ∧ b = 0
def Plane (p q x : V) := ∃ a b : ℚ, x = a • p + b • q

variable {p q r s x y z w : V}

theorem Independent.left (h : Independent p q) : p ≠ 0 := by
  intro he
  exact one_ne_zero (h 1 0 (by simp [he])).1

theorem Independent.right (h : Independent p q) : q ≠ 0 := by
  intro he
  exact one_ne_zero (h 0 1 (by simp [he])).2

theorem Independent.symm (h : Independent p q) : Independent q p := by
  intro a b he
  exact (h b a (by rw [add_comm,he])).symm

theorem Independent.of_ne (hp : p ≠ 0) (hn : ∀ a : ℚ, q ≠ a • p) : Independent p q := by
  intro a b he
  by_cases hb : b = 0
  · rw [hb,zero_smul,add_zero] at he
    exact ⟨(smul_eq_zero.mp he).resolve_right hp,hb⟩
  exfalso
  apply hn (b⁻¹ * -a)
  rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_right he,inv_smul_smul₀ hb]

theorem Independent.test (hp : p ≠ 0) (hx : pairing p x = 0) (hq : pairing q x ≠ 0) :
    Independent p q := by
  apply Independent.of_ne hp
  intro a ha
  exact hq (by rw [ha,pairing_smul_left,hx,mul_zero])

theorem Independent.mulRight (h : Independent p q) (hz : z ≠ 0) :
    Independent (K p z) (K q z) := by
  intro a b he
  apply h a b
  apply cancel' hz
  rwa [add_K,smul_K,smul_K]

theorem Independent.mulLeft (h : Independent p q) (hz : z ≠ 0) :
    Independent (K z p) (K z q) := by
  intro a b he
  apply h a b
  apply cancel hz
  rwa [K_add,K_smul,K_smul]

theorem Plane.left (p q : V) : Plane p q p := ⟨1,0,by simp⟩
theorem Plane.right (p q : V) : Plane p q q := ⟨0,1,by simp⟩

theorem Plane.kill (h : Plane p q y) (hp : pairing p x = 0) (hq : pairing q x = 0) :
    pairing y x = 0 := by
  obtain ⟨a,b,rfl⟩ := h
  simp [pairing_add_left,hp,hq]

theorem Plane.mulRight (h : Plane p q y) (z : V) : Plane (K p z) (K q z) (K y z) := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨a,b,by rw [add_K,smul_K,smul_K]⟩

theorem Plane.mulLeft (h : Plane p q y) (z : V) : Plane (K z p) (K z q) (K z y) := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨a,b,by rw [K_add,K_smul,K_smul]⟩

def combine (p q r s : V) : V →ₗ[ℚ] V where
  toFun a := a 0 • p + a 1 • q + (a 2 • r + a 3 • s)
  map_add' x y := by simp only [Pi.add_apply,add_smul]; ac_rfl
  map_smul' c x := by simp only [Pi.smul_apply,smul_eq_mul,smul_add,RingHom.id_apply,mul_smul]

theorem combine_surj (h : ∀ a b c e : ℚ,
    a • p + b • q + (c • r + e • s) = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0) (x : V) :
    ∃ a b c e : ℚ, x = a • p + b • q + (c • r + e • s) := by
  have hi : Function.Injective (combine p q r s) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    obtain ⟨h₀,h₁,h₂,h₃⟩ := h (x 0) (x 1) (x 2) (x 3) hx
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    exact h₃
  obtain ⟨a,ha⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi x
  exact ⟨_,_,_,_,ha.symm⟩

theorem span_perp (hp : Independent p q) (hr : Independent r s)
    (a : pairing p r = 0) (b : pairing p s = 0)
    (c : pairing q r = 0) (e : pairing q s = 0)
    (hx : pairing r x = 0) (hy : pairing s x = 0) : Plane p q x := by
  have split (i j k l : ℚ) (h : pairing r (i • p + j • q + (k • r + l • s)) = 0)
      (h' : pairing s (i • p + j • q + (k • r + l • s)) = 0) :
      k • r + l • s = 0 := by
    rw [pairing_add_right,pairing_comm r (i • p + j • q)] at h
    rw [pairing_add_right,pairing_comm s (i • p + j • q)] at h'
    rw [Plane.kill (show Plane p q (i • p+j • q) from ⟨_,_,rfl⟩) a c,zero_add] at h
    rw [Plane.kill (show Plane p q (i • p+j • q) from ⟨_,_,rfl⟩) b e,zero_add] at h'
    apply pairing_self_zero
    exact Plane.kill (show Plane r s (k • r+l • s) from ⟨_,_,rfl⟩) h h'
  have indep (i j k l : ℚ) (h : i • p + j • q + (k • r + l • s) = 0) :
      i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 := by
    have hh := split i j k l (by rw [h,pairing_zero]) (by rw [h,pairing_zero])
    rw [hh,add_zero] at h
    exact ⟨(hp i j h).1,(hp i j h).2,hr _ _ hh⟩
  obtain ⟨i,j,k,l,rfl⟩ := combine_surj indep x
  exact ⟨i,j,by rw [split i j k l hx hy,add_zero]⟩

end QuaternionComplexity.H
