import QuaternionComplexity.Imag.Catalog

/-! A checked transition transports the reduction of every wire. The
catalog at the end therefore contains all factors of the given supply.
The reduction of the coefficient identity is independent of the
enumeration of wire directions. -/
namespace QuaternionComplexity.Imag
open Finset

variable {n m g k : ℕ} {S T : Catalog} {A : Set (Vec m ℚ)} {x : Vec m ℚ} {i : ℕ}

def Catalog.wires (T : Catalog) (A : Set (Vec m ℚ)) (i : ℕ) :=
  ∀ x ∈ A, ∃ u, Reduce x u ∧ Bit (T.col (label u)) i

theorem Catalog.wires.ready (sm : Small m) (ha : T.wires A i) (h : Ready A x) :
    ∃ u, Reduce x u ∧ Bit (T.col (label u)) i := by
  obtain ⟨a,sa,y,hy,rfl⟩ := h
  obtain ⟨v,hv,hi⟩ := ha y hy
  obtain ⟨b,hb,hb'⟩ := Mod3.scale sa
  exact ⟨_,Reduce.scale hb' hv,by rw [label_smul sm hb];exact hi⟩

theorem Catalog.step {f} (sm : Small m) (hf : ExactTable m f) (s : S.covers m g)
    (ht : ∀ i < S.size, transition m f S T i) : T.covers m (g+1) := by
  intro k hk A hp
  by_cases he : k ≤ g
  · obtain ⟨i,hi,h⟩ := s _ he A hp
    obtain ⟨j,hj,t,_⟩ := transition_sound sm hf (ht _ hi) none (by simp)
    refine ⟨j,hj,?_⟩
    intro x hx
    obtain ⟨u,hu,hu'⟩ := h _ hx
    exact ⟨u,hu,t u hu'⟩
  have e : k = g+1 := by omega
  subst k
  cases hp with
  | @gate _ B x y p hx hy =>
    obtain ⟨i,hi,h⟩ := s _ le_rfl B p
    obtain ⟨u,hu,hu'⟩ := Catalog.wires.ready sm h hx
    obtain ⟨v,hv,hv'⟩ := Catalog.wires.ready sm h hy
    obtain ⟨j,hj,t,t'⟩ := transition_sound sm hf (ht _ hi) (some (u,v))
      (by simpa using And.intro hu' hv')
    refine ⟨j,hj,?_⟩
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl|hz
    · exact ⟨u+v,hu.add hv,t' (u,v) rfl⟩
    obtain ⟨w,hw,hw'⟩ := h z hz
    exact ⟨w,hw,t w hw'⟩

def Fits (T : Catalog) (a : Fin n → Vec m K) :=
  ∃ i < T.size, ∀ t, Bit (T.col (label (a t))) i

theorem Catalog.extract (sm : Small m) (h : T.covers m g) {a : Fin n → Vec m ℚ}
    (s : Supply a k) (hk : k ≤ g) :
    ∃ b, (∀ i, Reduce (a i) (b i)) ∧ Fits T b := by
  obtain ⟨A,p,hs⟩ := s
  obtain ⟨j,hj,hw⟩ := h _ hk A p
  choose b hb ht using fun i => Catalog.wires.ready sm hw (hs i)
  exact ⟨b,hb,j,hj,ht⟩

structure Reduced (d : D n) where
  a : Fin n → U
  b : Fin n → U
  c : Fin n → W
  left : ∀ t, Reduce (d.a t) (a t)
  right : ∀ t, Reduce (d.b t) (b t)
  out : ∀ t, Reduce (d.c t) (c t)

variable {d : D n}

theorem entry (i j : Fin 3) (k : Fin 4) :
    Mod3 (imagProduct (axis i) (axis j) k) (imagProduct (axis i) (axis j) k) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [imagProduct,pureQ,hamilton,axis] <;>
    first | exact Mod3.zero | exact Mod3.one | exact Mod3.one.neg

theorem Reduced.coeff (e : Reduced d) (i j : Fin 3) (k : Fin 4) :
    ∑ t, e.a t i * e.b t j * e.c t k = imagProduct (axis i) (axis j) k := by
  have r := Mod3.sum univ (fun t => ((e.left t i).mul (e.right t j)).mul (e.out t k))
  rw [d.coeff] at r
  exact r.unique (entry i j k)

theorem expose {l r q x y z : ℕ} {L R Q : Catalog} (s : Stages d l r q)
    (a : L.covers 3 x) (b : R.covers 3 y) (c : Q.covers 4 z)
    (hl : l ≤ x) (hr : r ≤ y) (hq : q ≤ z) :
    ∃ e : Reduced d, Fits L e.a ∧ Fits R e.b ∧ Fits Q e.c := by
  obtain ⟨u,hu,hU⟩ := Catalog.extract (.inl rfl) a s.left hl
  obtain ⟨v,hv,hV⟩ := Catalog.extract (.inl rfl) b s.right hr
  obtain ⟨w,hw,hW⟩ := Catalog.extract (.inr rfl) c s.output hq
  exact ⟨⟨u,v,w,hu,hv,hw⟩,hU,hV,hW⟩

def unrestricted : Catalog := ⟨1,fun _ => 1⟩

theorem unrestricted_covers (sm : Small m) (g : ℕ) : unrestricted.covers m g := by
  have hf : ExactTable m (joinLabel m) := fun _ _ _ _ _ => rfl
  induction g with
  | zero => exact Catalog.base sm (by decide) (by intro i;exact Nat.testBit_one_zero)
  | succ g ih =>
    refine Catalog.step sm hf ih ?_
    intro i hi
    have he : i = 0 := by change i < 1 at hi;omega
    subst i
    rcases sm with rfl|rfl <;> decide +kernel

end QuaternionComplexity.Imag
