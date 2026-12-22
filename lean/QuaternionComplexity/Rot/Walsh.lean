import QuaternionComplexity.Rot.Planes

/-! Project the even parts to the four coordinate axes. The three
diagonal outputs are the nonconstant rows of the Hadamard matrix. -/
namespace QuaternionComplexity.Rot

def χ : Fin 4 → V :=
  ![![1,1,1,1],![1,1,-1,-1],![1,-1,1,-1],![1,-1,-1,1]]

def coeff (x : V) (i : Fin 4) : ℚ := pairing x (χ i)

variable {i j k l : Fin 4} {x y D : V} {a b : ℚ}

theorem χ_zero : ∀ k, χ 0 k = 1 := by decide +kernel
theorem χ_ne : ∀ j k, χ j k ≠ 0 := by decide +kernel
theorem χ_sign : ∀ j, j ≠ 0 → ∃ k, χ j 0 = 1 ∧ χ j k = -1 := by decide +kernel
theorem coeff_χ : ∀ i j, coeff (χ i) j = 4 * axis i j := by decide +kernel

theorem coeff_axis (l j) : coeff (axis l) j = χ j l := axis_pairing _ _

theorem coeff_mix (a b : ℚ) (x y : V) (i) :
    coeff (a • x + b • y) i = a * coeff x i + b * coeff y i := by
  simp [coeff,pairing_add_left]

theorem coeff_scale (a : ℚ) (x : V) (i) : coeff (a • x) i = a * coeff x i :=
  pairing_smul_left _ _ _

theorem coeff_inj (e : ∀ i, coeff x i = coeff y i) : x = y := by
  have a := e 0
  have b := e 1
  have c := e 2
  have d := e 3
  simp [coeff,pairing,χ,Fin.sum_univ_succ] at a b c d
  funext i
  fin_cases i <;> norm_num <;> linarith

theorem skipTwo : ∀ i j : Fin 4, ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by decide
theorem skipThree : ∀ i j k : Fin 4, ∃ l : Fin 4, l ≠ i ∧ l ≠ j ∧ l ≠ k := by decide

def Line (u x : V) := ∃ c : ℚ, x = c • u

def Present (u x : V) := ∃ c : ℚ, c ≠ 0 ∧ x = c • u

theorem Line.scale {u} (h : Line u x) (a : ℚ) : Line u (a • x) := by
  obtain ⟨b,rfl⟩ := h
  exact ⟨a*b,(mul_smul ..).symm⟩

theorem Present.line {u} (h : Present u x) : Line u x := by
  obtain ⟨c,_,e⟩ := h
  exact ⟨_,e⟩

def Old (A : Fin 4 → Prop) (i : Fin 4) (x : V) :=
  (∃ j, j ≠ i ∧ Line (χ j) x) ∨ (∃ l, A l ∧ Line (axis l) x)

variable {A : Fin 4 → Prop}

theorem Old.zero (hi : i ≠ 0) (A : Fin 4 → Prop) : Old A i 0 :=
  .inl ⟨0,hi.symm,0,(zero_smul ..).symm⟩

theorem Old.scale (h : Old A i x) (a : ℚ) : Old A i (a • x) := by
  rcases h with ⟨j,hj,h⟩|⟨l,hl,h⟩
  · exact .inl ⟨_,hj,h.scale _⟩
  exact .inr ⟨_,hl,h.scale _⟩

theorem Old.no_add (h : Old A i x) (t : Old A i y) : ¬Present (χ i) (x+y) := by
  rintro ⟨c,hc,e⟩
  have aux {j l} {a b : ℚ} (hj : j ≠ i)
      (eq : a • χ j + b • axis l = c • χ i) : False := by
    obtain ⟨k,ki,kj⟩ := skipTwo i j
    have hk := congrArg (fun x => coeff x k) eq
    simp [coeff_mix,coeff_scale,coeff_χ,coeff_axis,axis,ki.symm,kj.symm,χ_ne] at hk
    have he := congrArg (fun x => coeff x i) eq
    simp [coeff_scale,coeff_χ,axis,hj,hk,hc] at he
  rcases h with ⟨j,hj,a,rfl⟩|⟨l,_,a,rfl⟩ <;>
    rcases t with ⟨k,hk,b,rfl⟩|⟨u,_,b,rfl⟩
  · have he := congrArg (fun x => coeff x i) e
    simp [coeff_mix,coeff_scale,coeff_χ,axis,hj,hk,hc] at he
  · exact aux hj e
  · rw [add_comm] at e;exact aux hk e
  obtain ⟨k,kl,ku⟩ := skipTwo l u
  have he := congrFun e k
  simp [axis,kl.symm,ku.symm,hc,χ_ne] at he

theorem Old.no_one (h : Old A i x) : ¬Present (χ i) x := by
  simpa only [zero_smul,add_zero] using h.no_add (h.scale 0)

theorem Present.mixed (hi : i ≠ 0) (h : Present (χ i) x)
    (y : V) (hy : ∀ l, 0 ≤ y l) : ¬Line y x := by
  obtain ⟨a,ha,rfl⟩ := h
  rintro ⟨b,e⟩
  obtain ⟨k,h₀,hk⟩ := χ_sign i hi
  have h := congrArg (fun z : V => z 0 * z k) e
  simp [h₀,hk] at h
  have hv : 0 ≤ b * y 0 * (b * y k) := by
    rw [mul_mul_mul_comm]
    exact mul_nonneg (mul_self_nonneg _) (mul_nonneg (hy _) (hy _))
  nlinarith [sq_pos_of_ne_zero ha]

end QuaternionComplexity.Rot
