import QuaternionComplexity.Imag.Budget

/-! Three non-coordinate targets would use every gate in a three-gate
stage. The third cannot be generated from the first two and the axes
when both of its slopes have the opposite signs. -/
namespace QuaternionComplexity.Imag
open Finset

variable {m g n : ℕ} {i j k : Fin m} {a b : ℚ} {x y z : Vec m ℚ}

def Good (i j k : Fin m) (a b : ℚ) (x : Vec m ℚ) :=
  (x j = 0 ∧ 0 ≤ a * x i * x k) ∨ (x i = 0 ∧ 0 ≤ b * x j * x k)

theorem Good.scale (h : Good i j k a b x) (c : ℚ) : Good i j k a b (c • x) := by
  rcases h with ⟨hz,h⟩|⟨hz,h⟩
  · left
    refine ⟨by simp [hz],?_⟩
    simp only [Pi.smul_apply,smul_eq_mul]
    convert mul_nonneg (sq_nonneg c) h using 1
    ring
  right
  refine ⟨by simp [hz],?_⟩
  simp only [Pi.smul_apply,smul_eq_mul]
  convert mul_nonneg (sq_nonneg c) h using 1
  ring

theorem Good.basis (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (p : Fin m) (a b : ℚ) :
    Good i j k a b (QuaternionComplexity.basis p) := by
  by_cases e : p = i
  · left; simp [QuaternionComplexity.basis,e,ij,ik]
  by_cases h : p = j
  · right; simp [QuaternionComplexity.basis,h,jk,ij.symm]
  left;simp [QuaternionComplexity.basis,h,e]

theorem Good.impossible (hx : Good i j k a b x) (hy : Good i j k a b y)
    (he : z = x+y) (hz : z k = 1) (hi : a * z i < 0) (hj : b * z j < 0) : False := by
  have neg {a v w : ℚ} (h : a*v < 0) (p : 0 ≤ a*v*w) : w ≤ 0 := by
    by_contra! hw
    exact (mul_neg_of_neg_of_pos h hw).not_ge p
  rw [he,Pi.add_apply] at hz hi hj
  rcases hx with ⟨xj,ux⟩|⟨xi,ux⟩ <;> rcases hy with ⟨yj,uy⟩|⟨yi,uy⟩
  · simp [xj,yj] at hj
  · rw [xj,zero_add] at hj
    rw [yi,add_zero] at hi
    exact zero_lt_one.not_ge (hz ▸ add_nonpos (neg hi ux) (neg hj uy) : (1:ℚ) ≤ 0)
  · rw [yj,add_zero] at hj
    rw [xi,zero_add] at hi
    exact zero_lt_one.not_ge (hz ▸ add_nonpos (neg hj ux) (neg hi uy) : (1:ℚ) ≤ 0)
  simp [xi,yi] at hi

structure Fan (i j k : Fin m) (x y z : Vec m ℚ) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  xk : x k = 1
  yk : y k = 1
  zk : z k = 1
  xj : x j = 0
  yi : y i = 0
  hi : x i * z i < 0
  hj : y j * z j < 0

def Obtains (S : Set (Vec m ℚ)) (x : Vec m ℚ) := ∃ v ∈ S, ∃ c : ℚ, c ≠ 0 ∧ x = c • v

theorem Obtains.of_scale {S : Set (Vec m ℚ)} {y : Vec m ℚ} (h : Ready S y)
    (nx : x ≠ 0) (he : ∃ c : ℚ, x = c • y) : Obtains S x := by
  obtain ⟨a,ha,w,hw,rfl⟩ := h
  obtain ⟨b,rfl⟩ := he
  rw [← mul_smul] at nx ⊢
  exact ⟨w,hw,b*a,fun e => nx (by rw [e,zero_smul]),rfl⟩

theorem Fan.lower (h : Fan i j k x y z) {S : Set (Vec m ℚ)} (p : Pool g S)
    (hg : g ≤ 3) (tx : Obtains S x) (ty : Obtains S y) (tz : Obtains S z) : False := by
  obtain ⟨u,hu,c,hc,ex⟩ := tx
  obtain ⟨v,hv,d,hd,ey⟩ := ty
  obtain ⟨w,hw,e,he,ez⟩ := tz
  let G := Good i j k (x i) (y j)
  have basisG (l) : G (basis l) := Good.basis h.ij h.ik h.jk _ _ _
  have gu : G u := by
    have e : G x := .inl ⟨h.xj,by rw [h.xk,mul_one];exact mul_self_nonneg _⟩
    have eq : c⁻¹ • x = u := by rw [ex,inv_smul_smul₀ hc]
    rw [← eq]
    exact Good.scale e _
  have gv : G v := by
    have e : G y := .inr ⟨h.yi,by rw [h.yk,mul_one];exact mul_self_nonneg _⟩
    have eq : d⁻¹ • y = v := by rw [ey,inv_smul_smul₀ hd]
    rw [← eq]
    exact Good.scale e _
  have nw : ¬ G w := by
    intro gw
    have gz : G z := by rw [ez];exact Good.scale gw e
    rcases gz with gz|gz
    · exact h.hj.ne (by rw [gz.1,mul_zero])
    exact h.hi.ne (by rw [gz.1,mul_zero])
  have nxi : x i ≠ 0 := fun ei => h.hi.ne (by rw [ei,zero_mul])
  have nyj : y j ≠ 0 := fun ej => h.hj.ne (by rw [ej,zero_mul])
  have uv : u ≠ v := by
    rintro rfl
    have yi := h.yi
    rw [ey,Pi.smul_apply,smul_eq_mul] at yi
    exact nxi (by rw [ex,Pi.smul_apply,smul_eq_mul,(mul_eq_zero.mp yi).resolve_left hd,mul_zero])
  have uw : u ≠ w := fun e => nw (e ▸ gu)
  have vw : v ≠ w := fun e => nw (e ▸ gv)
  obtain ⟨U,hU,mem⟩ := p.extras
  have inU {t l f} (ht : t ∈ S) (ne : l ≠ k) (hl : t l * f ≠ 0) (hk : t k ≠ 0) : t ∈ U := by
    rcases mem t ht with ⟨r,rfl⟩|e
    · by_cases h : r = k
      · exact (hl (by simp [basis,h,ne.symm])).elim
      exact (hk (by simp [basis,h])).elim
    exact e
  have ux := inU (l := i) (f := c) hu h.ik
    (by rw [mul_comm];exact fun e => nxi (by rw [ex,Pi.smul_apply,smul_eq_mul,e]))
    (fun e => one_ne_zero (h.xk.symm.trans (by rw [ex,Pi.smul_apply,smul_eq_mul,e,mul_zero])))
  have vy := inU (l := j) (f := d) hv h.jk
    (by rw [mul_comm];exact fun e => nyj (by rw [ey,Pi.smul_apply,smul_eq_mul,e]))
    (fun e => one_ne_zero (h.yk.symm.trans (by rw [ey,Pi.smul_apply,smul_eq_mul,e,mul_zero])))
  have wz := (mem w hw).resolve_left (by rintro ⟨a,rfl⟩;exact nw (basisG a))
  have eq : U = {u,v,w} := (eq_of_subset_of_card_le (show ({u,v,w} : Finset (Vec m ℚ)) ⊆ U from
      insert_subset ux (insert_subset vy (singleton_subset_iff.mpr wz)))
      (by rw [card_insert_of_notMem (by simp [uv,uw]),card_pair vw];omega)).symm
  have all (t) (ht : t ∈ S) : G t ∨ t = w := by
    rcases mem t ht with ⟨a,rfl⟩|hi
    · exact .inl (basisG a)
    rw [eq,mem_insert,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact .inl gu
    · exact .inl gv
    exact .inr rfl
  have good {g'} {T} (hp : Pool g' T) (hs : T ⊆ S) : ∀ t ∈ T, G t := by
    induction hp with
    | start => rintro _ ⟨a,rfl⟩;exact basisG a
    | @gate l T f r _ hf hr ih =>
      have sub := (Set.subset_insert (f+r) T).trans hs
      intro t ht
      rcases Set.mem_insert_iff.mp ht with rfl|ht
      · rcases all (f+r) (hs (Set.mem_insert _ _)) with h'|h'
        · exact h'
        obtain ⟨a,_,b,hb,rfl⟩ := hf
        obtain ⟨c,_,d,hd,rfl⟩ := hr
        rw [← h',smul_add] at ez
        exact False.elim (Good.impossible ((Good.scale (ih sub _ hb) a).scale e)
          ((Good.scale (ih sub _ hd) c).scale e) ez h.zk h.hi h.hj)
      exact ih sub _ ht
  exact nw (good p Set.Subset.rfl w hw)

end QuaternionComplexity.Imag
