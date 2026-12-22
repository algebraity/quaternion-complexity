import QuaternionComplexity.Residue.Spot

/-! A change of sign and the three adjacent transpositions on the
first mode. Each is orientation reversing. It exchanges the two other
modes and acts on each by a signed permutation. -/
namespace QuaternionComplexity.R3
open Imag

def turn (i : Fin 4) (x : W) : W :=
  ![![-x 0,x 1,x 2,x 3],![x 1,x 0,x 2,x 3],![x 0,x 2,x 1,x 3],![x 0,x 1,x 3,x 2]] i

def partner {F : Type*} [Neg F] (i : Fin 4) (b : Bool) (x : Vec 4 F) : Vec 4 F :=
  ![if b then ![-x 0,x 1,x 2,x 3] else ![x 0,-x 1,-x 2,-x 3],
    if b then ![-x 1,-x 0,x 2,x 3] else ![x 0,-x 1,x 3,-x 2],
    ![x 0,x 2,x 1,x 3],![x 0,x 1,x 3,x 2]] i

def mate (i : Fin 4) (b : Bool) : H.V →ₗ[ℚ] H.V where
  toFun := partner i b
  map_add' x y := by funext j;cases b <;> fin_cases i <;> fin_cases j <;> simp [partner,add_comm]
  map_smul' c x := by funext j;cases b <;> fin_cases i <;> fin_cases j <;> simp [partner]

theorem mate_axes (i b j) : Ready (Set.range basis) (mate i b (basis j)) := by
  have h : ∃ k, mate i b (basis j) = basis k ∨ mate i b (basis j) = -basis k := by
    revert i b j;decide +kernel
  obtain ⟨k,hk|hk⟩ := h
  · rw [hk];exact .of_mem ⟨k,rfl⟩
  exact ⟨_,.weight .neg,_,⟨k,rfl⟩,by rw [hk];simp [Weight.act]⟩

theorem Held.mate {A : Set W} {g} (h : Held A g) (i b) : Held (partner i b '' A) g := by
  obtain ⟨S,p,r⟩ := h
  obtain ⟨T,q,t⟩ := p.transport (R3.mate i b) (mate_axes i b)
  refine ⟨T,q,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  rcases r v hv with rfl|⟨x,hx,he⟩
  · left;funext j;cases b <;> fin_cases i <;> fin_cases j <;> simp [partner]
  right
  refine ⟨_,hx.transport _ t,?_⟩
  intro j
  cases b <;> fin_cases i <;> fin_cases j <;> simp [R3.mate,partner] <;>
    first | exact he _ | exact (he _).neg

theorem turn_tri (i) (x b c : W) :
    tri (turn i x) (partner i false c) (partner i true b) = tri x b c := by
  fin_cases i <;> simp [turn,partner,tri,prod,conjQ,hamilton,pairing,Fin.sum_univ_succ] <;> ring

theorem turn_norm (i) (x : W) : pairing (turn i x) (turn i x) = pairing x x := by
  fin_cases i <;> simp [turn,pairing,Fin.sum_univ_succ] <;> ring

theorem turn_sub (i) (x y : W) : turn i (x-y) = turn i x - turn i y := by
  funext j;fin_cases i <;> fin_cases j <;> simp [turn];ring

def Scope.move (s : Scope) (i : Fin 4) : Scope :=
  ⟨partner i false '' s.R, partner i true '' s.L⟩

def Spot.move (p : Spot) (i : Fin 4) : Spot :=
  ⟨partner i false p.c,partner i true p.b⟩

variable {s : Scope} {p q : Spot} {x : W}

theorem Scope.holds.move (h : s.holds p) (i) : (s.move i).holds (p.move i) :=
  ⟨⟨_,h.2,rfl⟩,⟨_,h.1,rfl⟩⟩

theorem Mid.move (h : Mid s) (i) : Mid (s.move i) :=
  ⟨h.2.mate i false,h.1.mate i true⟩

theorem Low.move (h : Low s) (i) : Low (s.move i) := by
  rcases h with ⟨a,b⟩|⟨a,b⟩|h
  · exact .inr (.inl ⟨b.mate i false,a.mate i true⟩)
  · exact .inl ⟨b.mate i false,a.mate i true⟩
  exact .inr (.inr (Mid.move h i))

theorem On.move (h : On x p) (i) : On (turn i x) (p.move i) := by
  rw [On,Spot.move,turn_norm]
  exact (turn_tri i _ _ _).trans h

theorem Apart.move (h : Apart x p q) (i) : Apart (turn i x) (p.move i) (q.move i) :=
  ⟨(turn_tri i _ _ _).trans h.2,(turn_tri i _ _ _).trans h.1⟩

end QuaternionComplexity.R3
