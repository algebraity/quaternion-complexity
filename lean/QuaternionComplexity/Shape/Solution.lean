import QuaternionComplexity.Shape.Extend
import QuaternionComplexity.Residue.Moves

/-! The first factors of a decomposition modulo three, with the
remaining two gate budgets charged before reduction. Signed changes
of axes on the first factors may exchange those two budgets. -/
namespace QuaternionComplexity.Shape
open Imag R3 Finset

variable {n N l r q : ℕ} {d : H.Decomp n} {s : Scope} {a : Labels n}

/-- The two opposite stages together have at most two extra gates. -/
def Paid (n : ℕ) (s : Scope) :=
  ∃ r q, Held s.L r ∧ Held s.R q ∧ 14-n ≤ r ∧ 14-n ≤ q ∧ r+q ≤ 2*(14-n)+2

def Realizes (f : Fin n → W) :=
  ∃ (s : Scope) (p : Fin n → Spot), Paid n s ∧ (∀ i, s.holds (p i)) ∧
    ∀ x y z : W, ∑ i, pairing (f i) x * pairing (p i).b y * pairing (p i).c z =
      tri x y z

def Admits (a : Labels n) := ∃ f, Realizes f ∧ a = label ∘ f

theorem lift_vec (x : W) : ∃ X, Reduce X x := by
  refine ⟨fun i => ((x i).val : ℚ),fun i => ⟨((x i).val : ℤ),1,by simp,by simp,?_⟩⟩
  simp

theorem admission (e : Bundle d s) (h : Paid n s) : Admits (label ∘ e.a) := by
  refine ⟨e.a,⟨s,fun i => ⟨e.b i,e.c i⟩,h,
    fun i => by simpa using e.holds i 1,?_⟩,rfl⟩
  intro x y z
  obtain ⟨X,hX⟩ := lift_vec x
  obtain ⟨Y,hY⟩ := lift_vec y
  obtain ⟨Z,hZ⟩ := lift_vec z
  have he := Mod3.sum univ fun i =>
    ((reduce_pair (e.left i) hX).mul (reduce_pair (e.right i) hY)).mul (reduce_pair (e.out i) hZ)
  rw [d.tri,H.cyclic] at he
  exact he.unique (reduce_pair (reduce_prod hY hZ) hX)

theorem Paid.move (h : Paid n s) (i) : Paid n (s.move i) := by
  obtain ⟨r,q,a,b,c,d,f⟩ := h
  exact ⟨q,r,b.mate i false,a.mate i true,d,c,by omega⟩

theorem partner_pair (i b) (x y : W) :
    pairing (partner i b x) (partner i b y) = pairing x y := by
  cases b <;> fin_cases i <;> simp [partner,pairing,Fin.sum_univ_succ] <;> ring

theorem partner_onto (i b) : Function.Surjective (partner (F := K) i b) := by
  intro x
  refine ⟨partner i b (partner i b (partner i b x)),?_⟩
  funext j;cases b <;> fin_cases i <;> fin_cases j <;> simp [partner]

theorem first_pair (i) (x y : W) :
    pairing (R3.turn i x) (R3.turn i y) = pairing x y := by
  fin_cases i <;> simp [R3.turn,pairing,Fin.sum_univ_succ] <;> ring

theorem turn_twice (i) (x : W) : R3.turn i (R3.turn i x) = x := by
  funext j;fin_cases i <;> fin_cases j <;> simp [R3.turn]

theorem Realizes.move {f : Fin n → W} (h : Realizes f) (i) :
    Realizes (R3.turn i ∘ f) := by
  obtain ⟨s,p,hp,hs,h⟩ := h
  refine ⟨s.move i,fun j => (p j).move i,hp.move i,fun j => (hs j).move i,?_⟩
  intro x y z
  obtain ⟨u,rfl⟩ : ∃ u, R3.turn i u = x := ⟨_,turn_twice i x⟩
  obtain ⟨b,rfl⟩ := partner_onto i true z
  obtain ⟨c,rfl⟩ := partner_onto i false y
  rw [turn_tri,← h]
  refine sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply,Spot.move,first_pair,partner_pair]
  ring

def roll : List (Fin 4) → W → W
  | [], x => x
  | i::l, x => R3.turn i (roll l x)

theorem Realizes.roll {f : Fin n → W} (h : Realizes f) (l) :
    Realizes (roll l ∘ f) := by
  induction l with
  | nil => exact h
  | cons i l ih => exact ih.move i

theorem Gate.roll {f : Fin N → W} {e} (h : Gate f e) (l) :
    Gate (roll l ∘ f) e := by
  induction l with
  | nil => exact h
  | cons v l ih =>
    obtain ⟨i,j,k,he,hi,hj,b,c,hb,hc,eq⟩ := ih
    refine ⟨i,j,k,he,hi,hj,b,c,hb,hc,?_⟩
    simp only [Function.comp_apply,Shape.roll] at eq ⊢
    rw [eq]
    funext m;fin_cases v <;> fin_cases m <;> simp [R3.turn,add_comm]

end QuaternionComplexity.Shape
