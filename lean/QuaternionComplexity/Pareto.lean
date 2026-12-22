import QuaternionComplexity.High.Tail

/-! Translate the list formulation of the front to the usual
pointwise notion of Pareto optimality. With redundant instructions
permitted, bilinear circuits of positive product count can also
achieve every larger pair of exact counts. -/
namespace QuaternionComplexity

def ParetoOptimal (A : ℕ → ℕ → Prop) (p g : ℕ) :=
  A p g ∧ ∀ q k, A q k → ¬ Dominates (q,k) (p,g)

theorem IsFront.mem_iff {A : ℕ → ℕ → Prop} {P}
    (h : IsFront A P) (p g : ℕ) : (p,g) ∈ P ↔ ParetoOptimal A p g := by
  constructor
  · intro hm
    refine ⟨h.realizes _ hm,?_⟩
    rintro q k hq ⟨hq₁,hk₁,hlt⟩
    obtain ⟨⟨r,s⟩,hr,hr₁,hs₁⟩ := h.covers _ _ hq
    have he := h.minimal _ hr _ hm (hr₁.trans hq₁) (hs₁.trans hk₁)
    cases he
    simp only at hr₁ hs₁ hq₁ hk₁ hlt
    omega
  rintro ⟨ha,hp⟩
  obtain ⟨⟨q,k⟩,hm,hq,hk⟩ := h.covers _ _ ha
  have ht := hp q k (h.realizes _ hm)
  simp only [Dominates] at ht hq hk
  have e : q = p := by omega
  have f : k = g := by omega
  rwa [← e,← f]

variable {F : Type*} [Field F] {a b d l r p o g m k : ℕ} {f : Vec a F → Vec b F → Vec d F}

namespace Circuit

variable (c : Circuit a b d l r p o)

/-- A gate whose result is not routed to the outputs. -/
def spareGate (hp : 0 < p) : Circuit a b d l r p (o+1) where
  left := c.left
  right := c.right
  products := c.products
  output := c.output.gate .pos ⟨0,by omega⟩ .pos ⟨0,by omega⟩
  ports i := ((c.ports i).1,(c.ports i).2.succ)

theorem spareGate_expand (hp : 0 < p) (x : Vec p F) :
    (c.spareGate hp).expand x = c.expand x := by
  funext j
  simp only [expand,spareGate,Stage.run,Fin.cons_succ]

theorem spareGate_run (hp : 0 < p) (x : Vec a F) (y : Vec b F) :
    (c.spareGate hp).run x y = c.run x y := by
  rw [run,spareGate_expand];rfl

theorem spareGate_live (hp : 0 < p) (h : c.live) : (c.spareGate hp).live := by
  intro i
  rw [spareGate_expand]
  exact h i

def skipFirst := Stage.after (Stage.axes (n := p+1)) Fin.succ c.output

theorem skipFirst_width : c.skipFirst.width = p+1+o := by
  have h := c.output.after_width (Stage.axes (n := p+1)) Fin.succ
  unfold skipFirst
  omega

/-- An unused product. Its output column is zero. -/
def spareProduct (hp : 0 < p) : Circuit a b d l r (p+1) o where
  left := c.left
  right := c.right
  products := Fin.cons (c.products ⟨0,hp⟩) c.products
  output := c.skipFirst.rewidth c.skipFirst_width
  ports j := ((c.ports j).1, Fin.cast c.skipFirst_width (c.skipFirst.index (c.ports j).2))

theorem spareProduct_expand (hp : 0 < p) (x : Vec (p+1) F) :
    (c.spareProduct hp).expand x = c.expand (fun i => x i.succ) := by
  funext j
  have h := c.skipFirst.eval c.skipFirst_width x (c.ports j).2
  unfold skipFirst at h
  rw [Stage.after_eval] at h
  simp only [expand,spareProduct,skipFirst,h,Stage.run]

theorem spareProduct_run (hp : 0 < p) (x : Vec a F) (y : Vec b F) :
    (c.spareProduct hp).run x y = c.run x y := by
  rw [run,spareProduct_expand]
  simp only [run,spareProduct,Fin.cons_succ]

end Circuit

theorem BilinearLiveAt.raise_gates (h : BilinearLiveAt f p g) (hp : 0 < p) (hg : g ≤ k) :
    BilinearLiveAt f p k := by
  induction k, hg using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    obtain ⟨l,r,o,c,hl,rfl,he⟩ := ih
    exact ⟨l,r,o+1,c.spareGate hp,c.spareGate_live hp hl,rfl,
      fun x y => (c.spareGate_run hp x y).trans (he x y)⟩

theorem BilinearAt.raise_counts (h : BilinearAt f p g) (hp : 0 < p) (hm : p ≤ m) (hg : g ≤ k) :
    BilinearAt f m k := by
  have hh : BilinearAt f p k := by
    induction k, hg using Nat.le_induction with
    | base => exact h
    | succ k _ ih =>
      obtain ⟨l,r,o,c,rfl,he⟩ := ih
      exact ⟨l,r,o+1,c.spareGate hp,rfl,fun x y => (c.spareGate_run hp x y).trans (he x y)⟩
  induction m, hm using Nat.le_induction with
  | base => exact hh
  | succ m hpm ih =>
    obtain ⟨l,r,o,c,hg,he⟩ := ih
    exact ⟨l,r,o,c.spareProduct (hp.trans_le hpm),hg,
      fun x y => (c.spareProduct_run _ x y).trans (he x y)⟩

end QuaternionComplexity
