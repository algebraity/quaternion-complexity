import QuaternionComplexity.Imag.Solid

/-! Two different mixed supports exhaust a two-gate stage. All other
directions are source wires or rescalings of the same two mixtures. -/
namespace QuaternionComplexity.Imag
open Finset

variable {m n g : ℕ} {w x y : Vec m ℚ} {u v : Vec m K} {a b : ℚ}

theorem shared (hx : Reduce x u) (hy : Reduce y v) (ha : Scale a) (hb : Scale b)
    (e : x = a • w) (f : y = b • w) (k) : u k = 0 ↔ v k = 0 := by
  obtain ⟨r,hr,ar⟩ := Mod3.scale ha
  obtain ⟨s,hs,bs⟩ := Mod3.scale hb
  have eq : b • x = a • y := by rw [e,f,smul_comm]
  have red := Reduce.scale bs hx
  rw [eq] at red
  have h := congrFun (red.unique (Reduce.scale ar hy)) k
  simp only [Pi.smul_apply,smul_eq_mul] at h
  constructor
  · intro hu
    rw [hu,mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hr
  intro hv
  rw [hv,mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hs

theorem not_basis (h : Mixed u) (r : Reduce x u) (e : x = a • w) :
    ¬ ∃ i, w = basis i := by
  rintro ⟨i,rfl⟩
  obtain ⟨j,k,ne,hj,hk⟩ := h
  by_cases ij : i = j
  · exact (r k).ne hk (by rw [e];simp [basis,ij,ne])
  exact (r j).ne hj (by rw [e];simp [basis,ij])

theorem solid {A : Fin n → Vec m ℚ} {B : Fin n → Vec m K} (s : Supply A g)
    (hg : g ≤ 2) (r : ∀ i, Reduce (A i) (B i)) {u v : Fin n}
    (hu : Mixed (B u)) (hv : Mixed (B v))
    (ne : ∃ k, B u k ≠ 0 ∧ B v k = 0) (t k) : A t k = 0 ↔ B t k = 0 := by
  constructor
  · intro he
    have h := r t k
    rw [he] at h
    exact h.unique .zero
  intro he
  obtain ⟨S,p,ready⟩ := s
  have lift (h : Mixed (B t)) : A t k = 0 := solid_mixed hg p (ready t) (r t) h k he
  obtain ⟨U,hU,member⟩ := p.extras
  obtain ⟨a,ha,x,hx,ex⟩ := ready u
  obtain ⟨b,hb,y,hy,ey⟩ := ready v
  have ux := (member x hx).resolve_left (not_basis hu (r u) ex)
  have vy := (member y hy).resolve_left (not_basis hv (r v) ey)
  have nxy : x ≠ y := by
    rintro rfl
    obtain ⟨j,h₁,h₂⟩ := ne
    exact h₁ ((shared (r u) (r v) ha hb ex ey j).mpr h₂)
  have set : U = {x,y} :=
    (eq_of_subset_of_card_le (show ({x,y} : Finset (Vec m ℚ)) ⊆ U from insert_subset ux (singleton_subset_iff.mpr vy))
      (by rw [card_pair nxy];omega)).symm
  obtain ⟨c,hc,z,hz,ez⟩ := ready t
  rcases member z hz with ⟨i,rfl⟩|hz'
  · by_cases hi : i = k
    · obtain ⟨v,hv,rv⟩ := Mod3.scale hc
      have rr := r t k
      rw [ez,Pi.smul_apply,smul_eq_mul,show (basis i : Vec m ℚ) k = 1 by simp [basis,hi],
        mul_one] at rr
      exact (hv ((rv.unique rr).trans he)).elim
    rw [ez]
    simp [basis,hi]
  have transfer {j} {a : ℚ} (h : Mixed (B j)) (ha : Scale a) (ea : A j = a • z) : A t k = 0 := by
    obtain ⟨w,p,n,hw,hp⟩ := h
    exact lift ⟨w,p,n,fun e => hw ((shared (r t) (r j) hc ha ez ea w).mp e),
      fun e => hp ((shared (r t) (r j) hc ha ez ea p).mp e)⟩
  rw [set,mem_insert,mem_singleton] at hz'
  rcases hz' with rfl|rfl
  · exact transfer hu ha ex
  exact transfer hv hb ey

end QuaternionComplexity.Imag
