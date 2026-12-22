import QuaternionComplexity.Imag.Search

/-! Two signed coordinate permutations generate the 24 orientations
of the imaginary axes. They preserve the tensor and all three stage
budgets over the rationals, including the dyadic scale restriction. -/
noncomputable section
namespace QuaternionComplexity.Imag
open Finset

variable {n l r q : ℕ} {d : D n}

def spin {F : Type*} [Neg F] (b : Bool) (x : Vec 3 F) : Vec 3 F :=
  if b then ![x 2,x 1,-x 0] else ![x 0,-x 2,x 1]

def spin4 {F : Type*} [Neg F] (b : Bool) (x : Vec 4 F) : Vec 4 F :=
  if b then ![x 0,x 3,x 2,-x 1] else ![x 0,x 1,-x 3,x 2]

def turn (b : Bool) : V →ₗ[ℚ] V where
  toFun := spin b
  map_add' x y := by funext i;cases b <;> fin_cases i <;> simp [spin,add_comm]
  map_smul' c x := by funext i;cases b <;> fin_cases i <;> simp [spin]

def turn4 (b : Bool) : H.V →ₗ[ℚ] H.V where
  toFun := spin4 b
  map_add' x y := by funext i;cases b <;> fin_cases i <;> simp [spin4,add_comm]
  map_smul' c x := by funext i;cases b <;> fin_cases i <;> simp [spin4]

theorem turn_axes (b i) : Ready (Set.range basis) (turn b (basis i)) := by
  have h : ∃ j, turn b (basis i) = basis j ∨ turn b (basis i) = -basis j := by
    revert b i;decide +kernel
  obtain ⟨j,hj|hj⟩ := h
  · rw [hj];exact .of_mem ⟨j,rfl⟩
  exact ⟨_,.weight .neg,_,⟨j,rfl⟩,by rw [hj];simp [Weight.act]⟩

theorem turn4_axes (b i) : Ready (Set.range basis) (turn4 b (basis i)) := by
  have h : ∃ j, turn4 b (basis i) = basis j ∨ turn4 b (basis i) = -basis j := by
    revert b i;decide +kernel
  obtain ⟨j,hj|hj⟩ := h
  · rw [hj];exact .of_mem ⟨j,rfl⟩
  exact ⟨_,.weight .neg,_,⟨j,rfl⟩,by rw [hj];simp [Weight.act]⟩

theorem turn_pair (b) (x y : V) : pairing (turn b x) (turn b y) = pairing x y := by
  cases b <;> simp [turn,spin,pairing,Fin.sum_univ_succ] <;> ring

theorem turn_surj (b) : Function.Surjective (turn b) := by
  intro x
  refine ⟨turn b (turn b (turn b x)),?_⟩
  funext i;cases b <;> fin_cases i <;> simp [turn,spin]

theorem turn_product (b) (x y : V) :
    imagProduct (turn b x) (turn b y) = turn4 b (imagProduct x y) := by
  funext i
  cases b <;> fin_cases i <;> simp [turn,turn4,spin,spin4,imagProduct,hamilton,pureQ] <;> ring

def move (b : Bool) (d : D n) : D n where
  a t := turn b (d.a t)
  b t := turn b (d.b t)
  c t := turn4 b (d.c t)
  eval x y k := by
    obtain ⟨u,rfl⟩ := turn_surj b x
    obtain ⟨v,rfl⟩ := turn_surj b y
    have he : ∑ t, (pairing (d.a t) u * pairing (d.b t) v) • d.c t = imagProduct u v := by
      funext i
      rw [sum_apply]
      exact d.eval u v i
    simp only [turn_pair,turn_product,← he,map_sum,map_smul,sum_apply,Pi.smul_apply,smul_eq_mul]

theorem move_stages (b) (s : Stages d l r q) : Stages (move b d) l r q :=
  ⟨s.left.transport (turn b) (turn_axes b),s.right.transport (turn b) (turn_axes b),
    s.output.transport (turn4 b) (turn4_axes b)⟩

def Reduced.move (b : Bool) (e : Reduced d) : Reduced (Imag.move b d) where
  a t := spin b (e.a t)
  b t := spin b (e.b t)
  c t := spin4 b (e.c t)
  left t i := by cases b <;> fin_cases i <;> simp [Imag.move,turn,spin] <;>
    first | exact e.left _ _ | exact (e.left _ _).neg
  right t i := by cases b <;> fin_cases i <;> simp [Imag.move,turn,spin] <;>
    first | exact e.right _ _ | exact (e.right _ _).neg
  out t i := by cases b <;> fin_cases i <;> simp [Imag.move,turn4,spin4] <;>
    first | exact e.out _ _ | exact (e.out _ _).neg

end QuaternionComplexity.Imag
