import QuaternionComplexity.Hamilton.Gates

/-! At eight products, every genuinely new gate touches an unused wire.
With one such wire h, the images of the inputs modulo h have at most
three directions. This proof also covers a zero or redundant wire. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset

variable {n g m : ℕ} {d : Decomp n} {u v w z : V}

def Reduction (z : V) := ∃ i j, i ≠ j ∧ Inside ![z,basis j] (basis i)

theorem Reduction.axis (i : Fin 4) : Reduction (basis i) := by
  obtain ⟨j,hj⟩ := exists_ne i
  exact ⟨i,j,hj.symm,Inside.elem _ 0⟩

theorem Reduction.first {i j : Fin 4} (h : Mix (basis i) (basis j) z) (hz : z ≠ 0) :
    Reduction z := by
  by_cases he : i = j
  · subst j
    obtain ⟨a,b,_,_,rfl⟩ := h.eqn
    have hab : a+b ≠ 0 := by
      intro he
      apply hz
      rw [← add_smul,he,zero_smul]
    obtain ⟨j,hj⟩ := exists_ne i
    refine ⟨i,j,hj.symm,fun x hx => ?_⟩
    have p : pairing (a • basis i + b • basis i) x = 0 := hx 0
    rw [← add_smul,pairing_smul_left] at p
    exact (mul_eq_zero.mp p).resolve_left hab
  exact ⟨i,j,he,fun _ hx => h.left (hx 0) (hx 1)⟩

namespace Bank

variable (B : Bank d g)

theorem fresh_helper (hn : n = 8) (hu : u ∈ B.used) (hv : v ∈ B.used)
    (hw : w ∈ B.used) (h : Mix u v w) : w = u ∨ w = v := by
  by_contra! ne
  have := (B.pos _).mpr hu
  have := (B.pos _).mpr hv
  have := (B.pos _).mpr hw
  by_cases e : u = v
  · subst v
    have := B.self ne.1.symm h
    omega
  have := B.triple e ne.1.symm ne.2.symm h
  omega

theorem eight_used (hn : n = 8) : 8 ≤ B.used.card := by
  have h := sum_le_card_nsmul B.used B.occ 1 (fun v _ => by have := B.one v; omega)
  rw [B.total (Subset.refl _),smul_eq_mul,mul_one] at h
  exact hn.symm.le.trans h

theorem quotient {ι : Type*} (hn : n = 8)
    (hl : ∀ v ∈ B.nodes, v = z ∨ v ∈ B.used)
    (X : Finset ι) (U : ι → Fin m → V) (hz : ∀ i, Inside (U i) z)
    (hb : ∀ j, ∃ i ∈ X, Inside (U i) (basis j)) :
    ∀ w ∈ B.nodes, ∃ i ∈ X, Inside (U i) w := by
  refine B.closed (fun w => ∃ i ∈ X, Inside (U i) w) hb ?_
  intro u hu v hv w hw h pu pv
  rcases hl w hw with rfl|hw'
  · obtain ⟨i,hi,_⟩ := pu
    exact ⟨i,hi,hz i⟩
  rcases hl u hu with rfl|hu'
  · obtain ⟨i,hi,hi'⟩ := pv
    exact ⟨i,hi,h.closed (hz i) hi'⟩
  rcases hl v hv with rfl|hv'
  · obtain ⟨i,hi,hi'⟩ := pu
    exact ⟨i,hi,h.closed hi' (hz i)⟩
  rcases B.fresh_helper hn hu' hv' hw' h with rfl|rfl
  · exact pu
  exact pv

theorem no_helper (hn : n = 8) (hl : ∀ v ∈ B.nodes, v = z ∨ v ∈ B.used) : False := by
  have singleton (h : ∀ v ∈ B.nodes, ∃ i : Fin 4, Inside ![basis i] v) : False := by
    have b := B.cover (k := 1) univ (fun i => ![basis i]) (by simpa using h)
      (by simp [required,hn])
    simp [hn] at b
  by_cases hz : z = 0
  · subst z
    apply singleton
    simpa using B.quotient hn hl univ (fun i => ![basis i]) (fun _ => Inside.zero _)
      (fun i => ⟨i,mem_univ _,Inside.elem _ 0⟩)
  have hr : Reduction z := by
    by_contra hred
    have base : ∀ w ∈ B.nodes, ∃ i, w = basis i := by
      refine B.closed (fun w => ∃ i, w = basis i) (fun i => ⟨i,rfl⟩) ?_
      rintro _ hu _ hv w hw h ⟨i,rfl⟩ ⟨j,rfl⟩
      have hit (i : Fin 4) (hi : basis i ∈ B.nodes) : basis i ∈ B.used :=
        (hl _ hi).resolve_left (fun h => hred (h ▸ Reduction.axis i))
      rcases hl w hw with rfl|hw'
      · exact (hred (Reduction.first h hz)).elim
      rcases B.fresh_helper hn (hit _ hu) (hit _ hv) hw' h with h|h
      · exact ⟨i,h⟩
      exact ⟨j,h⟩
    apply singleton
    intro v hv
    obtain ⟨i,rfl⟩ := base _ hv
    exact ⟨i,Inside.elem _ 0⟩
  obtain ⟨i,j,hij,he⟩ := hr
  let X := univ.erase i
  have c := B.quotient hn hl X (fun k => ![z,basis k]) (fun _ => Inside.elem _ 0)
    (fun k => by
      by_cases hk : k = i
      · subst k
        exact ⟨j,mem_erase.mpr ⟨hij.symm,mem_univ _⟩,he⟩
      exact ⟨k,mem_erase.mpr ⟨hk,mem_univ _⟩,Inside.elem _ 1⟩)
  have b := B.cover (k := 2) _ _ c (by simp [required,hn])
  simp [X,hn] at b

end Bank

theorem eight_gates (h : Supply d.a g) (hn : n = 8) : 6 ≤ g := by
  obtain ⟨B⟩ := bank h
  by_contra! hg
  have := B.eight_used hn
  have := B.card
  have he : (B.nodes \ B.used).card ≤ 1 := by rw [card_sdiff_of_subset B.subset]; omega
  obtain ⟨z,hz⟩ := card_le_one_iff_subset_singleton.mp he
  apply B.no_helper (z := z) hn
  intro v hv
  by_cases he : v ∈ B.used
  · exact .inr he
  exact .inl (mem_singleton.mp (hz (mem_sdiff.mpr ⟨hv,he⟩)))

end QuaternionComplexity.H
