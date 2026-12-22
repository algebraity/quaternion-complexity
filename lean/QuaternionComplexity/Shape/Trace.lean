import QuaternionComplexity.Shape.Cut

/-! Read every instruction from the supply proof. Keep rational
values for the subspace bounds and reduced values for the final
finite check. A term can refer to any occurrence of its wire. -/
noncomputable section
namespace QuaternionComplexity.Shape
open Imag Finset

structure Trace (S : Set H.V) (g : ℕ) where
  F : Fin (4+g) → H.V
  f : Fin (4+g) → W
  s : Fin 4 → Fin (4+g)
  G : Graph (4+g)
  length : G.length = g
  range : Set.range F = S
  axes : ∀ i, f (s i) = axis i
  red : ∀ i, Reduce (F i) (f i)
  gates : ∀ e ∈ G, Gate f e
  reach : Reaches s G
  cut : Cut F G

variable {g n N : ℕ} {S : Set H.V} {d : H.Decomp n}

theorem Trace.find (r : Trace S g) {x} (h : Ready S x) :
    ∃ i c, Scale c ∧ x = c • r.F i := by
  obtain ⟨c,hc,v,hv,rfl⟩ := h
  rw [← r.range] at hv
  obtain ⟨i,rfl⟩ := hv
  exact ⟨i,c,hc,rfl⟩

theorem extend {x y} (r : Trace S g) (hx : Ready S x) (hy : Ready S y) :
    Nonempty (Trace (insert (x+y) S) (g+1)) := by
  obtain ⟨i,a,ha,rfl⟩ := r.find hx
  obtain ⟨j,b,hb,rfl⟩ := r.find hy
  obtain ⟨s,hs,h₁⟩ := Mod3.scale ha
  obtain ⟨t,ht,h₂⟩ := Mod3.scale hb
  refine ⟨⟨Fin.cons _ r.F,Fin.cons (s • r.f i + t • r.f j) r.f,
    fun k => (r.s k).succ,next r.G i j,by simp [next,r.length],?_,by simp [r.axes],?_,?_,
    r.reach.nextGate i j,r.cut.add (v := a • r.F i + b • r.F j) ⟨a,b,ha,hb,rfl⟩⟩⟩
  · refine Eq.trans ?_ (congrArg (insert (a • r.F i + b • r.F j)) r.range)
    ext v
    constructor
    · rintro ⟨k,rfl⟩
      cases k using Fin.cases with
      | zero => exact Set.mem_insert _ _
      | succ k => exact Set.mem_insert_of_mem _ ⟨k,rfl⟩
    rintro (rfl|⟨k,rfl⟩)
    · exact ⟨0,rfl⟩
    exact ⟨k.succ,rfl⟩
  · intro k
    cases k using Fin.cases with
    | zero => exact (Reduce.scale h₁ (r.red i)).add (Reduce.scale h₂ (r.red j))
    | succ k => exact r.red k
  intro e he
  rcases List.mem_cons.mp he with rfl|he
  · exact ⟨_,_,_,rfl,Fin.succ_ne_zero i,Fin.succ_ne_zero j,s,t,hs,ht,rfl⟩
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
  obtain ⟨l,m,k,rfl,hl,hm,c,f,hc,hf,he⟩ := r.gates _ hu
  exact ⟨l.succ,m.succ,k.succ,by simp [shift],Fin.succ_injective _ |>.ne hl,
    Fin.succ_injective _ |>.ne hm,c,f,hc,hf,he⟩

theorem trace (p : Pool g S) : Nonempty (Trace S g) := by
  induction p with
  | start =>
    exact ⟨⟨basis,axis,id,[],rfl,rfl,fun _ => rfl,Reduce.axis,by simp,
      fun _ h _ => h,Cut.start _⟩⟩
  | gate _ hx hy ih =>
    obtain ⟨r⟩ := ih
    exact extend r hx hy

def support (w : Weights N) : Mask N := univ.filter fun i => 0 < w i

theorem Trace.many (r : Trace S g) (p : Pool g S) (t : Fin n → Fin (4+g))
    (h : ∀ i, ∃ c : ℚ, d.a i = c • r.F (t i)) (hn : n = 10) :
    7 ≤ (support (weight t)).card := by
  classical
  let B : H.Bank d g :=
    ⟨univ.image r.F,by simpa [r.range] using p,card_image_le.trans (by simp),
      r.F ∘ t,fun i => mem_image_of_mem _ (mem_univ _),h⟩
  have sub : B.used ⊆ (support (weight t)).image r.F := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    refine mem_image.mpr ⟨t i,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    exact card_pos.mpr ⟨i,by simp⟩
  exact (B.ten_used hn).trans ((card_le_card sub).trans card_image_le)

theorem extract (h : Supply d.a g) (a : Fin n → W) (ha : ∀ i, Reduce (d.a i) (a i)) :
    ∃ (w : Weights (4+g)) (G : Graph (4+g)), G.length = g ∧ (n = 10 → 7 ≤ (support w).card) ∧
      Nonempty (Plan (label ∘ a) w G) := by
  obtain ⟨S,p,hs⟩ := h
  obtain ⟨r⟩ := trace p
  choose t c hc he using fun i => r.find (hs i)
  refine ⟨weight t,r.G,r.length,r.many (d := d) p t (fun i => ⟨_,he i⟩),?_⟩
  refine ⟨⟨r.f,t,r.s,r.axes,?_,rfl,?_,r.gates,r.reach⟩⟩
  · intro i
    obtain ⟨u,hu,hv⟩ := Mod3.scale (hc i)
    have red := ha i
    rw [he i] at red
    rw [Function.comp_apply,red.unique (Reduce.scale hv (r.red (t i))),label_smul (.inr rfl) hu]
  intro X
  obtain ⟨m,U,hm,hU⟩ := r.cut X
  rw [mass_eq]
  refine le_trans (Nat.add_le_add_left (mono_required (by omega : m ≤ X.card - hits r.G X)) _)
    (H.left_cap d U _ ?_)
  intro i hi
  rw [he]
  exact (hU _ (mem_filter.mp hi).2).scale _

end QuaternionComplexity.Shape
