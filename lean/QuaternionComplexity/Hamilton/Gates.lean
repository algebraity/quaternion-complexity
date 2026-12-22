import QuaternionComplexity.Hamilton.Capacity

/-! Reason about all gates of a pool by closure, keeping the actual
source wires of each gate. The two inputs may be identical. -/
namespace QuaternionComplexity.H
noncomputable section
open Finset

variable {n g : ℕ} {d : Decomp n}

structure Mix (u v w : V) : Prop where
  eqn : ∃ a b : ℚ, Scale a ∧ Scale b ∧ w = a • u + b • v

variable {u v w : V}

theorem Mix.closed {m : ℕ} {U : Fin m → V} (h : Mix u v w)
    (hu : Inside U u) (hv : Inside U v) : Inside U w := by
  obtain ⟨a,b,_,_,rfl⟩ := h.eqn
  exact (hu.scale a).add (hv.scale b)

theorem Mix.pair {x : V} (h : Mix u v w) (hu : pairing u x = 0)
    (hv : pairing v x = 0) : pairing w x = 0 := by
  obtain ⟨a,b,_,_,rfl⟩ := h.eqn
  simp [pairing_add_left,hu,hv]

theorem Mix.left {x : V} (h : Mix u v w) (hw : pairing w x = 0)
    (hv : pairing v x = 0) : pairing u x = 0 := by
  obtain ⟨a,b,ha,_,rfl⟩ := h.eqn
  simpa [pairing_add_left,hv,ha.ne] using hw

theorem Mix.swap (h : Mix u v w) : Mix v u w := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h.eqn
  exact ⟨b,a,hb,ha,add_comm _ _⟩

namespace Bank

variable (B : Bank d g)

theorem closed (P : V → Prop) (base : ∀ i, P (basis i))
    (step : ∀ u ∈ B.nodes, ∀ v ∈ B.nodes, ∀ w ∈ B.nodes, Mix u v w → P u → P v → P w) :
    ∀ w ∈ B.nodes, P w := by
  have aux {k} {S : Set V} (p : Pool k S) (sub : S ⊆ (B.nodes : Set V)) : ∀ w ∈ S, P w := by
    induction p with
    | start => rintro _ ⟨i,rfl⟩; exact base i
    | @gate k S x y _ hx hy ih =>
      have inc := (Set.subset_insert (x+y) S).trans sub
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl|hw
      · obtain ⟨a,ha,u,hu,rfl⟩ := hx
        obtain ⟨b,hb,v,hv,rfl⟩ := hy
        exact step u (inc hu) v (inc hv) _ (sub (Set.mem_insert _ _))
          ⟨a,b,ha,hb,rfl⟩ (ih inc _ hu) (ih inc _ hv)
      exact ih inc _ hw
  exact aux B.pool Set.Subset.rfl

theorem triple (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (h : Mix u v w) :
    B.occ u + B.occ v + B.occ w + 6 ≤ n := by
  have hi := B.cap ![u,v] {u,v,w} (by
    simp
    exact ⟨Inside.elem _ 0,Inside.elem _ 1,h.closed (Inside.elem _ 0) (Inside.elem _ 1)⟩)
  simpa [huv,huw,hvw,required,add_assoc] using hi

theorem self (hne : u ≠ w) (h : Mix u u w) :
    B.occ u + B.occ w + 7 ≤ n := by
  have hi := B.cap ![u] {u,w} (by
    simp
    exact ⟨Inside.elem _ 0,h.closed (Inside.elem _ 0) (Inside.elem _ 0)⟩)
  simpa [hne,required] using hi

theorem repeat_isolated (hn : n ≤ 9) (all : B.nodes ⊆ B.used)
    (hu : u ∈ B.nodes) (hv : v ∈ B.nodes) (hw : w ∈ B.nodes) (h : Mix u v w)
    (hu' : u ≠ w) (hv' : v ≠ w) :
    B.occ u ≤ 1 ∧ B.occ v ≤ 1 ∧ B.occ w ≤ 1 := by
  have := (B.pos u).mpr (all hu)
  have := (B.pos v).mpr (all hv)
  have := (B.pos w).mpr (all hw)
  by_cases he : u = v
  · subst v
    have := B.self hu' h
    omega
  have := B.triple he hu' hv' h
  omega

theorem no_isolated (hn : n ≤ 9) (all : B.nodes ⊆ B.used) (z : V) : B.occ z ≤ 1 := by
  by_contra! hz
  have hz' := B.subset ((B.pos z).mp (by omega))
  have axis_z : ∃ i, z = basis i := by
    by_contra! ne
    apply B.closed (fun w => w ≠ z) (fun i => (ne i).symm) _ z hz' rfl
    intro u hu v hv w hw h eu ev ew
    subst w
    have := B.repeat_isolated hn all hu hv hw h eu ev
    omega
  obtain ⟨i,rfl⟩ := axis_z
  have perp : ∀ v ∈ B.nodes, v = basis i ∨ pairing v (axis i) = 0 := by
    apply B.closed
    · intro j
      by_cases he : j = i
      · exact .inl (by rw [he])
      exact .inr (by simp [basis,he])
    intro u hu v hv w hw h eu ev
    by_cases h₁ : u = w
    · rwa [← h₁]
    by_cases h₂ : v = w
    · rwa [← h₂]
    have hrep := B.repeat_isolated hn all hu hv hw h h₁ h₂
    right
    apply h.pair
    · exact eu.resolve_left (fun e => by rw [e] at hrep; omega)
    exact ev.resolve_left (fun e => by rw [e] at hrep; omega)
  have b := B.slice (axis i) (by intro h; have := congrFun h i; simp [axis] at this)
    (B.nodes.erase (basis i)) (fun v hv => (perp v (mem_erase.mp hv).2).resolve_left
      (mem_erase.mp hv).1)
  have e := add_sum_erase B.nodes B.occ hz'
  rw [B.total B.subset] at e
  have := B.one (basis i)
  omega

include B in
theorem nine (hn : n = 9) : 5 ≤ g := by
  have h := B.total (Subset.refl B.used)
  have hm : 8 ≤ B.used.card := by
    by_cases h₁ : ∀ v ∈ B.used, B.occ v ≤ 1
    · have := sum_le_card_nsmul _ _ _ h₁
      simp only [smul_eq_mul,mul_one] at this
      rw [h] at this
      omega
    push Not at h₁
    obtain ⟨u,hu,he⟩ := h₁
    have hoe := B.one u
    have hs := sum_le_card_nsmul (B.used.erase u) B.occ 1 (fun v hv => by
      have := B.two (mem_erase.mp hv).1
      omega)
    simp only [smul_eq_mul,mul_one,card_erase_of_mem hu] at hs
    have e := add_sum_erase B.used B.occ hu
    rw [h] at e
    have hh : n ≤ B.occ u + (B.used.card - 1) := e.symm.le.trans (Nat.add_le_add_left hs (B.occ u))
    omega
  by_contra! hg
  have hc := B.card
  have he := eq_of_subset_of_card_le B.subset (by omega)
  have hs := sum_le_card_nsmul B.nodes B.occ 1
    (fun v _ => B.no_isolated (by omega) he.ge v)
  rw [B.total B.subset,smul_eq_mul,mul_one] at hs
  omega

end Bank

theorem nine_gates (h : Supply d.a g) (hn : n = 9) : 5 ≤ g := by
  obtain ⟨B⟩ := bank h
  exact B.nine hn

end
end QuaternionComplexity.H
