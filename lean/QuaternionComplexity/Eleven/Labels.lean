import QuaternionComplexity.Eleven.Chain

/-! Normalize the links along the chain. Only the representatives
change. Each term still has its own scalar coefficient. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset

variable {n g : ℕ} {d : Decomp n} {a : Fin n → V}
abbrev Label := Fin 7

def row (f : Fin 4 → V) : Label → V :=
  ![f 0,f 1,f 2,f 3,f 0 + f 1,f 2 + f 3,(f 0 + f 1) + (f 2 + f 3)]

def values (x : V) : Label → ℚ :=
  ![x 0,x 1,x 2,x 3,x 0 + x 1,x 2 + x 3,(x 0 + x 1) + (x 2 + x 3)]

structure Frame (a : Fin n → V) where
  f : Fin 4 → V
  tag : Fin n → Label
  amp : Fin n → ℚ
  eqn : ∀ i, a i = amp i • row f (tag i)

theorem rescale (a : ℚ) (ha : a ≠ 0) (x : V) : ∃ c : ℚ, x = c • (a • x) :=
  ⟨a⁻¹,(inv_smul_smul₀ ha x).symm⟩

def Represents (f : Fin 4 → V) (x : V) := ∃ i, ∃ c : ℚ, x = c • row f i

def ScaledRow (f : Fin 4 → V) (x : V) := ∃ i, ∃ c : ℚ, Scale c ∧ x = c • row f i

theorem Chain.scaled {S : Set V} (h : Chain S) : ∃ f, ∀ x ∈ S, ScaledRow f x := by
  obtain ⟨a,b,c,d,p,q,z,hab,hcd,hpq,hs⟩ := h
  obtain ⟨i,j,hi,hj,rfl⟩ := hpq.eqn
  obtain ⟨e,f,he,hf,rfl⟩ := hab.eqn
  obtain ⟨k,l,hk,hl,rfl⟩ := hcd.eqn
  let F : Fin 4 → V := ![(i*e) • a,(i*f) • b,(j*k) • c,(j*l) • d]
  refine ⟨F,?_⟩
  intro x hx
  rcases hs _ hx with (rfl|rfl|rfl)|(rfl|rfl|rfl)|rfl
  · exact ⟨0,_,(hi.mul he).inv,(inv_smul_smul₀ (hi.mul he).ne _).symm⟩
  · exact ⟨1,_,(hi.mul hf).inv,(inv_smul_smul₀ (hi.mul hf).ne _).symm⟩
  · refine ⟨4,i⁻¹,hi.inv,?_⟩
    change _ = i⁻¹ • ((i*e) • a + (i*f) • b)
    rw [mul_smul,mul_smul,← smul_add,inv_smul_smul₀ hi.ne]
  · exact ⟨2,_,(hj.mul hk).inv,(inv_smul_smul₀ (hj.mul hk).ne _).symm⟩
  · exact ⟨3,_,(hj.mul hl).inv,(inv_smul_smul₀ (hj.mul hl).ne _).symm⟩
  · refine ⟨5,j⁻¹,hj.inv,?_⟩
    change _ = j⁻¹ • ((j*k) • c + (j*l) • d)
    rw [mul_smul,mul_smul,← smul_add,inv_smul_smul₀ hj.ne]
  exact ⟨6,1,Scale.one,by simp [F,row,smul_add,mul_smul]⟩

theorem Chain.reps {S : Set V} (h : Chain S) : ∃ f, ∀ x ∈ S, Represents f x := by
  obtain ⟨f,hf⟩ := h.scaled
  refine ⟨f,fun x hx => ?_⟩
  obtain ⟨i,c,_,e⟩ := hf x hx
  exact ⟨i,c,e⟩

theorem frame_sources (h : Supply d.a 3) (hn : n = 11) :
    ∃ A : Frame d.a, ∀ i, ScaledRow A.f (basis i) := by
  obtain ⟨B⟩ := bank h
  obtain ⟨f,hf⟩ := (B.chain hn rfl).scaled
  have hr (i) : Represents f (d.a i) := by
    obtain ⟨c,hc⟩ := B.repr i
    obtain ⟨j,z,_,hz⟩ := hf _ (B.mem i)
    exact ⟨j,c*z,by rw [hc,hz,mul_smul]⟩
  choose t c e using hr
  exact ⟨⟨f,t,c,e⟩,fun i => hf _ (B.pool.axes i)⟩

theorem frame (h : Supply d.a 3) (hn : n = 11) : Nonempty (Frame d.a) := by
  obtain ⟨A,_⟩ := frame_sources (d := d) h hn
  exact ⟨A⟩

namespace Frame

variable (A : Frame a)

def atTags (L : Finset Label) : Finset (Fin n) := {i | A.tag i ∈ L}
def freq (j : Label) := #{i | A.tag i = j}

@[simp] theorem mem_tags {L : Finset Label} {i} :
    i ∈ A.atTags L ↔ A.tag i ∈ L := by simp [atTags]

theorem count (L : Finset Label) : (A.atTags L).card = ∑ i ∈ L, A.freq i :=
  (sum_card_fiberwise_eq_card_filter univ L A.tag).symm

theorem total : n = A.freq 0 + (A.freq 1 + (A.freq 2 + (A.freq 3 +
    (A.freq 4 + (A.freq 5 + A.freq 6))))) := by
  have h := A.count univ
  simpa [atTags,Label,Fin.sum_univ_succ] using h

def coords : V →ₗ[ℚ] V := LinearMap.pi (fun i => innerLin (A.f i))

theorem pairing_row (x : V) (j : Label) : pairing (row A.f j) x = values (A.coords x) j := by
  fin_cases j <;> simp [row,values,coords,pairing_add_left]

theorem eval (x : V) (i) : pairing (a i) x = A.amp i * values (A.coords x) (A.tag i) := by
  rw [A.eqn i,pairing_smul_left,A.pairing_row]

theorem bijective (A : Frame d.a) : Function.Bijective A.coords := by
  have hi : Function.Injective A.coords := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hz : values 0 = 0 := by
      funext j; fin_cases j <;> simp [values]
    apply cancel' (y := axis 0) (by intro he; have := congrFun he 0; simp [axis] at this)
    apply d.vanish
    intro i
    left
    simp [A.eval x i,hx,hz]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩

end Frame
end QuaternionComplexity.H
