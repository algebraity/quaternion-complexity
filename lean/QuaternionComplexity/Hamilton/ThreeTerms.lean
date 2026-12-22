import QuaternionComplexity.Hamilton.Rectangle

noncomputable section
namespace QuaternionComplexity.H
open Finset

variable {n : ℕ} {d : Decomp n} {A B : Finset (Fin n)} {t i j : Fin n} {z : V}

theorem Box.expose (h : Box d A B) (ht : A ∩ B = {t,i,j}) :
    ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ Off d.a A x ∧ Off d.b B y ∧ pairing (d.a i) x = 0 ∧
      pairing (d.b j) y = 0 ∧ pairing (d.a t) x ≠ 0 ∧ pairing (d.b t) y ≠ 0 ∧ d.c t ≠ 0 := by
  obtain ⟨x,hx,ha,hi⟩ := h.left (d.a i)
  obtain ⟨y,hy,hb,hj⟩ := h.right (d.b j)
  have eq : A ∩ B = {i,j,t} := by rw [ht]; ext; simp; tauto
  have nz : K x y ≠ 0 := fun he => hy (cancel hx he)
  rw [corner (d := d) ha hb eq hi hj] at nz
  exact ⟨x,y,hx,hy,ha,hb,hi,hj,fun e => nz (by rw [e,zero_mul,zero_smul]),
    fun e => nz (by rw [e,mul_zero,zero_smul]),fun e => nz (by rw [e,smul_zero])⟩

theorem Box.no_single (h : Box d A B) (ht : A ∩ B = {t,i,j})
    (hz : ∀ k ∈ A ∩ B, k ≠ t → pairing (d.c k) z = 0) : pairing (d.c t) z = 0 := by
  obtain ⟨p,_,np,_,hp,_,hi,_,pa,_,_⟩ := h.expose ht
  obtain ⟨_,v,_,nv,_,hv,_,vi,_,vb,_⟩ := h.expose (i := j) (j := i) (t := t)
    (by rw [ht]; ext; simp; tauto)
  obtain ⟨q,nq,hq,qt⟩ := h.left (d.a t)
  obtain ⟨w,nw,hw,wt⟩ := h.right (d.b t)
  have eq₁ := corner (d := d) hq hv ht qt vi
  have eq₂ := corner (d := d) hp hw (t := i) (i := t) (j := j)
    (by rw [ht]; ext; simp; tauto) hi wt
  let a := pairing (d.a j) q * pairing (d.b j) v
  let b := pairing (d.a j) p * pairing (d.b j) w
  change K p w = b • d.c j at eq₂
  have nb : b ≠ 0 := fun e => nw (cancel np (eq₂.trans (by rw [e,zero_smul])))
  have mixed : K q v = K ((a*b⁻¹) • p) w := by
    rw [smul_K,eq₁,eq₂]
    change a • d.c j = (a*b⁻¹) • b • d.c j
    rw [mul_smul a b⁻¹,inv_smul_smul₀ nb]
  have h₁ : pairing (K p w) z = 0 := by rw [column (d := d) hp hw t hz,wt,mul_zero,zero_mul]
  have h₂ : pairing (K q w) z = 0 := by rw [column (d := d) hq hw t hz,qt,zero_mul,zero_mul]
  have ht' := transfer (Plane.right p q) nq ⟨a*b⁻¹,0,by simp⟩ mixed h₁ h₂
  rw [column (d := d) hp hv t hz] at ht'
  exact (mul_eq_zero.mp ht').resolve_left (mul_ne_zero pa vb)

theorem Box.columns (h : Box d A B) (hc : (A ∩ B).card ≤ 3) (ht : t ∈ A ∩ B) :
    d.c t ≠ 0 ∧ ∀ z, (∀ k ∈ A ∩ B, k ≠ t → pairing (d.c k) z = 0) → pairing (d.c t) z = 0 := by
  obtain ⟨i,j,_,_,_,e⟩ := tri_two h hc ht
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hnt⟩ := h.expose e
  exact ⟨hnt,fun _ => h.no_single e⟩

end QuaternionComplexity.H
