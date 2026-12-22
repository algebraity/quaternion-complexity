import QuaternionComplexity.Square.Products

/-! A product output equal to a signed 2 x₀ xᵢ needs a scaled
coordinate as an operand. This statement is about exact polynomials,
so a wire with a mixed higher-degree part cannot play that role. -/
noncomputable section
namespace QuaternionComplexity.Sq
open MvPolynomial Finset
open scoped Classical

variable {m : ℕ} {S : Set (Pol 4)} {G P : Finset (Pol 4)}

def Scaled (p : Pol 4) : Prop :=
  ∃ (i : Fin 4) (c : ℚ), c ≠ 0 ∧ c ≠ 1 ∧ p = C c * X i

theorem Scaled.killed {p : Pol 4} (h : Scaled p) : zeroOn p := by
  obtain ⟨_,_,_,_,rfl⟩ := h
  intro x _
  simp

theorem Scaled.mem {p : Pol 4} (h : Scaled p) (t : Ledger zeroOn m S G P)
    (hp : p ∈ S) : p ∈ G := by
  apply t.must_gate hp h.killed
  · obtain ⟨i,c,hc,_,rfl⟩ := h
    intro h'
    have hh := congrFun h' (fun _ => 1)
    simp [hc] at hh
  · obtain ⟨i,c,_,hc,rfl⟩ := h
    intro j hj
    have hh := congrArg (eval (fun _ => (1 : ℚ))) hj
    simp [hc] at hh

private theorem const_factor {u v : Pol 4} {c : ℚ} (hc : c ≠ 0)
    (he : u*v = C c) : ∃ a, a ≠ (0 : ℚ) ∧ u = C a := by
  have hu : IsUnit u := IsUnit.of_mul_eq_one (v*C c⁻¹) (by
    rw [← mul_assoc,he,← map_mul,mul_inv_cancel₀ hc,map_one])
  obtain ⟨a,ha,h⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  exact ⟨a,ha.ne_zero,h⟩

private theorem left_factor {u v : Pol 4} {i j : Fin 4} {c : ℚ}
    (hc : c ≠ 0) (hc' : c ≠ 1) (hv : constantCoeff v = 0)
    (he : u*v = C c * (X i * X j)) (hi : X i ∣ u) :
    Scaled u ∨ Scaled v := by
  obtain ⟨w,rfl⟩ := hi
  have hw : w*v = C c * X j := by
    apply mul_left_cancel₀ (X_ne_zero i)
    rw [← mul_assoc,he]
    ring
  have hj : X j ∣ w*v := ⟨C c,by rw [hw,mul_comm]⟩
  rcases X_prime.dvd_or_dvd hj with ⟨z,hz⟩|⟨z,hz⟩
  · have he' : v*z = C c := by
      apply mul_left_cancel₀ (X_ne_zero j)
      rw [hz] at hw
      calc
        _ = X j * z * v := by ring
        _ = X j * C c := hw.trans (mul_comm _ _)
    obtain ⟨a,ha,rfl⟩ := const_factor hc he'
    simp [ha] at hv
  · subst v
    have he' : w*z = C c := by
      apply mul_left_cancel₀ (X_ne_zero j)
      calc
        _ = w*(X j*z) := by ring
        _ = X j * C c := hw.trans (mul_comm _ _)
    obtain ⟨a,ha,rfl⟩ := const_factor hc he'
    by_cases h : a = 1
    · subst a
      rw [map_one,one_mul] at he'
      exact .inr ⟨j,c,hc,hc',by rw [he',mul_comm]⟩
    exact .inl ⟨i,a,ha,h,mul_comm _ _⟩

private theorem scale_of_product (t : Ledger zeroOn m S G P)
    {c : ℚ} (hc : c ≠ 0) (hc' : c ≠ 1) (i : Fin 3)
    (hp : C c * (X 0 * X i.succ) ∈ P) : ∃ w ∈ G, Scaled w := by
  obtain ⟨u,hu,v,hv,he⟩ := t.factor hp
  have hd : X 0 ∣ u*v := ⟨C c * X i.succ,by rw [← he]; ring⟩
  have hs : Scaled u ∨ Scaled v := by
    rcases X_prime.dvd_or_dvd hd with h|h
    · exact left_factor hc hc' (t.cc hv) he.symm h
    · exact (left_factor hc hc' (t.cc hu) ((mul_comm v u).trans he.symm) h).symm
  rcases hs with h|h
  · exact ⟨u,h.mem t hu,h⟩
  exact ⟨v,h.mem t hv,h⟩

private theorem ip_gate_or_scale (t : Ledger zeroOn m S G P) (h : Outputs S) (i : Fin 3) :
    (∃ w : G, w.val = ip i ∨ w.val = -ip i) ∨ ∃ w ∈ G, Scaled w := by
  rcases h.im i with hi|hi
  · rcases t.sources hi (ip_zero i) with ⟨j,hj⟩|hg|hp
    · have hh := congrArg (eval (fun _ => (1 : ℚ))) hj
      norm_num [ip] at hh
    · exact .inl ⟨⟨_,hg⟩,.inl rfl⟩
    exact .inr (scale_of_product t (by norm_num : (2 : ℚ) ≠ 0) (by norm_num) i hp)
  · have hz : zeroOn (-ip i) := fun x hx => by simp [ip_zero i x hx]
    rcases t.sources hi hz with ⟨j,hj⟩|hg|hp
    · have hh := congrArg (eval (fun _ => (1 : ℚ))) hj
      norm_num [ip] at hh
    · exact .inl ⟨⟨_,hg⟩,.inr rfl⟩
    right
    apply scale_of_product t (by norm_num : (-2 : ℚ) ≠ 0) (by norm_num) i
    simpa [ip] using hp

theorem scaled_gate (t : Ledger zeroOn m S G P) (h : Outputs S) (hg : G.card ≤ 2) :
    ∃ w ∈ G, Scaled w := by
  by_contra hf
  choose f he using fun i => (ip_gate_or_scale t h i).resolve_right hf
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hn
    let x : Vec 4 ℚ := Fin.cons 1 (axis i)
    have e₁ : eval x (ip i) = 2 := by simp [x,ip,axis]
    have e₂ : eval x (ip j) = 0 := by simp [x,ip,axis,hn]
    have hh := congrArg (fun k : G => eval x k.val) hij
    change eval x (f i).val = eval x (f j).val at hh
    rcases he i with h₁|h₁ <;> rcases he j with h₂|h₂ <;>
      norm_num [h₁,h₂,e₁,e₂] at hh
  have hl := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin,Fintype.card_coe] at hl
  omega

end QuaternionComplexity.Sq
