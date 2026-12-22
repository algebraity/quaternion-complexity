import QuaternionComplexity.Eight.Coordinates

/-! The two source pairs determine perpendicular normal directions.
No normalization by square roots is required. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset

variable {d : Decomp 8} {B : Bank d 6} {a b c e u v w h g x y p q : V} {i j k l : Fin 4}

structure Band8 (h g p a b : V) : Prop where
  hp : pairing h p = 0
  gp : pairing g p = 0
  ap : pairing a p ≠ 0
  bp : pairing b p ≠ 0
  ne : a ≠ b
  src : ∀ t, pairing (ax t) p ≠ 0 → ax t = a ∨ ax t = b
  left : ∃ i, a = ax i
  right : ∃ i, b = ax i

theorem Band8.swap (f : Band8 h g p a b) : Band8 h g p b a :=
  ⟨f.hp,f.gp,f.bp,f.ap,f.ne.symm,fun t ht => (f.src t ht).symm,f.right,f.left⟩

theorem Band8.mem (f : Band8 h g p a b) (H : Helpers8 B h g) (hu : u ∈ B.nodes)
    (he : pairing u p ≠ 0) : u ∈ B.used := by
  rcases H.cases hu with hu|rfl|rfl
  · exact hu
  · exact (he f.hp).elim
  exact (he f.gp).elim

theorem Band8.used (f : Band8 h g p a b) (H : Helpers8 B h g) : a ∈ B.used := by
  obtain ⟨i,hi⟩ := f.left
  exact f.mem H (by rw [hi];exact B.pool.axes i) f.ap

theorem Band8.edge (f : Band8 h g p a b) (H : Helpers8 B h g) (m : Mix a b u) :
    Edge8 B p u a b := ⟨f.used H,f.swap.used H,f.ap,f.bp,f.ne,m⟩

def normal8 (a b g : V) := pairing g b • a + (-pairing g a) • b

theorem normal8_perp (a b g : V) : pairing g (normal8 a b g) = 0 := by
  simp only [normal8,pairing_add_right,pairing_smul_right]
  ring

theorem normal8_off (ha : pairing x a = 0) (hb : pairing x b = 0) (g) :
    pairing x (normal8 a b g) = 0 := by simp [normal8,pairing_add_right,-neg_smul,ha,hb]

theorem normal8_band (ne : i ≠ j) (hi : pairing x (ax i) ≠ 0) (hj : pairing x (ax j) ≠ 0)
    (hh : pairing h (normal8 (ax i) (ax j) x) = 0)
    (hg : pairing g (normal8 (ax i) (ax j) x) = 0) :
    Band8 h g (normal8 (ax i) (ax j) x) (ax i) (ax j) := by
  refine ⟨hh,hg,?_,?_,fun e => ne (ax_inj e),?_,⟨i,rfl⟩,⟨j,rfl⟩⟩
  · simpa [normal8,pairing_add_right,-neg_smul,ne] using hj
  · simpa [normal8,pairing_add_right,-neg_smul,ne.symm] using hi
  intro t ht
  by_contra! he
  exact ht (normal8_off (by simp [show t ≠ i from fun e => he.1 (e ▸ rfl)])
    (by simp [show t ≠ j from fun e => he.2 (e ▸ rfl)]) _)

theorem Shift8.off (he : Shift8 a h u) (ha : pairing a x = 0) (hh : pairing h x = 0) :
    pairing u x = 0 := by
  rcases he with rfl|he
  · exact ha
  exact he.pair ha hh

theorem Shift8.active (he : Shift8 a h u) (ha : pairing a x ≠ 0) (hh : pairing h x = 0) :
    pairing u x ≠ 0 := by
  rcases he with rfl|he
  · exact ha
  exact fun e => ha (he.left e hh)

theorem Parents8.bands (m : Parents8 B h g u v i j k l) :
    ∃ p q A, Band8 h g p (ax k) (ax l) ∧ Band8 h g q (ax i) (ax j) ∧ Halves d p q A := by
  have H := m.helpers
  have t := m.axes
  obtain ⟨hk,gk⟩ := H.outside m.first t.ik.symm t.jk.symm
  obtain ⟨hl,gl⟩ := H.outside m.first t.il.symm t.jl.symm
  have hi : pairing h (ax i) ≠ 0 := by
    intro he
    exact pairing_self_ne (ax_ne i) (m.first.left he (by simp [t.ij.symm]))
  have hj : pairing h (ax j) ≠ 0 := by
    intro he
    exact pairing_self_ne (ax_ne j) (m.first.swap.left he (by simp [t.ij]))
  let p := normal8 (ax k) (ax l) g
  let q := normal8 (ax i) (ax j) h
  have kq : pairing (ax k) q = 0 := normal8_off (by simp [t.ik.symm]) (by simp [t.jk.symm]) _
  have lq : pairing (ax l) q = 0 := normal8_off (by simp [t.il.symm]) (by simp [t.jl.symm]) _
  have hq : pairing h q = 0 := normal8_perp _ _ _
  have gq := m.second.pair (m.up.off kq hq) (m.vp.off lq hq)
  have L : Band8 h g p (ax k) (ax l) :=
    normal8_band t.kl gk gl (normal8_off hk hl _) (normal8_perp _ _ _)
  have R : Band8 h g q (ax i) (ax j) := normal8_band t.ij hi hj hq gq
  have pq : pairing p q = 0 := flip (normal8_off (flip kq) (flip lq) _)
  obtain ⟨A,ha⟩ := H.halves_of (p := p) (q := q)
    (fun e => L.ap (by rw [e,pairing_zero])) (fun e => R.ap (by rw [e,pairing_zero]))
    pq L.hp R.hp L.gp R.gp (fun a => by
      by_cases he : pairing (ax a) p = 0
      · exact .inl he
      exact .inr (by rcases L.src a he with e|e; rwa [e];rwa [e]))
  exact ⟨p,q,A,L,R,ha⟩

end QuaternionComplexity.H
