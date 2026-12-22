import QuaternionComplexity.Slice.Term

/-! Multiplication by a quaternion coordinate unit on the right of
the second factor is canceled by the inverse on the left of the last
factor. Both maps are signed permutations, so they preserve costs.
We can choose a representative for one designated product. -/
namespace QuaternionComplexity.Slice
open Imag R3

def twist {F : Type*} [Neg F] (i : Fin 4) (r : Bool) (x : Vec 4 F) : Vec 4 F :=
  if r then ![x,![x 1,-x 0,x 3,-x 2],![x 2,-x 3,-x 0,x 1],![x 3,x 2,-x 1,-x 0]] i
  else ![x,![-x 1,x 0,x 3,-x 2],![-x 2,-x 3,x 0,x 1],![-x 3,x 2,-x 1,x 0]] i

def rotate (i : Fin 4) (r : Bool) : H.V →ₗ[ℚ] H.V where
  toFun := twist i r
  map_add' x y := by funext j;cases r <;> fin_cases i <;> fin_cases j <;> simp [twist,add_comm]
  map_smul' c x := by funext j;cases r <;> fin_cases i <;> fin_cases j <;> simp [twist]

theorem rotate_axes (i r j) : Ready (Set.range basis) (rotate i r (basis j)) := by
  have h : ∃ k, rotate i r (basis j) = basis k ∨ rotate i r (basis j) = -basis k := by
    revert i r j;decide +kernel
  obtain ⟨k,hk|hk⟩ := h
  · rw [hk];exact .of_mem ⟨k,rfl⟩
  exact ⟨_,.weight .neg,_,⟨k,rfl⟩,by rw [hk];simp [Weight.act]⟩

theorem twist_held {A : Set W} {k} (h : Held A k) (i r) : Held (twist i r '' A) k := by
  obtain ⟨S,p,h⟩ := h
  obtain ⟨T,q,t⟩ := p.transport (rotate i r) (rotate_axes i r)
  refine ⟨T,q,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  rcases h _ hv with rfl|⟨x,hx,he⟩
  · left;funext j;cases r <;> fin_cases i <;> fin_cases j <;> simp [twist]
  refine .inr ⟨_,hx.transport _ t,?_⟩
  intro j
  cases r <;> fin_cases i <;> fin_cases j <;> simp [rotate,twist] <;>
    first | exact he _ | exact (he _).neg

theorem twist_pair (i r) (x y : W) :
    pairing (twist i r x) (twist i r y) = pairing x y := by
  cases r <;> fin_cases i <;> simp [twist,pairing,Fin.sum_univ_succ] <;> ring

theorem twist_onto (i r) : Function.Surjective (twist (F := K) i r) := by
  intro x
  refine ⟨twist i r (twist i r (twist i r x)),?_⟩
  funext j;cases r <;> fin_cases i <;> fin_cases j <;> simp [twist]

theorem twist_tri (i) (x y z : W) :
    tri x (twist i false y) (twist i true z) = tri x y z := by
  fin_cases i <;> simp [twist,tri,prod,conjQ,hamilton,pairing,Fin.sum_univ_succ] <;> ring

def anchor : ℕ := 92647

theorem adjust (x : W) : ∃ i, Bit anchor (label (twist i false x)) := by
  revert x;decide +kernel

theorem arrange {n : ℕ} {f : Fin n → W} (h : Shape.Realizes f) (j : Fin n) :
    ∃ (s : Scope) (p : Fin n → Spot), Shape.Paid n s ∧ (∀ t, s.holds (p t)) ∧
      Bit anchor (label (p j).b) ∧
      ∀ x y z : W, ∑ i, pairing (f i) x * pairing (p i).b y * pairing (p i).c z = tri x y z := by
  obtain ⟨s,p,⟨l,r,hl,hr,hw⟩,hs,he⟩ := h
  obtain ⟨i,hi⟩ := adjust (p j).b
  refine ⟨⟨_,_⟩,fun t => ⟨twist i false (p t).b,twist i true (p t).c⟩,
    ⟨l,r,twist_held hl i false,twist_held hr i true,hw⟩,
    fun t => ⟨⟨_,(hs t).1,rfl⟩,⟨_,(hs t).2,rfl⟩⟩,hi,?_⟩
  intro x y z
  obtain ⟨u,rfl⟩ := twist_onto i false y
  obtain ⟨v,rfl⟩ := twist_onto i true z
  simp only [twist_pair,twist_tri,he]

end QuaternionComplexity.Slice
