import QuaternionComplexity.Hamilton.Transfer

/-! A three-term rectangular restriction has no output functional
isolating just one column. It suffices to be able to annihilate one
extra linear form on either input. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset

variable {n : ℕ} {d : Decomp n} {a : Fin n → V} {A B : Finset (Fin n)}
    {x y z : V} {i j t : Fin n}

def Off (a : Fin n → V) (A : Finset (Fin n)) (x : V) := ∀ i ∉ A, pairing (a i) x = 0
def Broad (a : Fin n → V) (A : Finset (Fin n)) :=
  ∀ u : V, ∃ x ≠ 0, Off a A x ∧ pairing u x = 0

theorem Broad.of_two (p q : V) (h : ∀ i ∉ A, Inside ![p,q] (a i)) : Broad a A := by
  intro u
  obtain ⟨x,hx,he,hu⟩ := Flat.more ![p,q] (by decide) u
  exact ⟨x,hx,fun i hi => h i hi x he,hu⟩

structure Box (d : Decomp n) (A B : Finset (Fin n)) : Prop where
  left : Broad d.a A
  right : Broad d.b B

theorem hit (hx : x ≠ 0) (ha : Off d.a A x) (hy : y ≠ 0) (hb : Off d.b B y) :
    ∃ i ∈ A ∩ B, pairing (d.a i) x ≠ 0 ∧ pairing (d.b i) y ≠ 0 := by
  by_contra! bad
  apply hy
  apply cancel hx
  apply d.vanish
  intro i
  by_cases a : i ∈ A
  · by_cases b : i ∈ B
    · exact or_iff_not_imp_left.mpr (bad i (mem_inter.mpr ⟨a,b⟩))
    exact .inr (hb i b)
  exact .inl (ha i a)

theorem Box.lower (h : Box d A B) : 3 ≤ (A ∩ B).card := by
  obtain ⟨a,na,ha,_⟩ := h.left 0
  obtain ⟨b,nb,hb,_⟩ := h.right 0
  obtain ⟨i,hi,_⟩ := hit (d := d) na ha nb hb
  obtain ⟨x,hx,ea,ei⟩ := h.left (d.a i)
  obtain ⟨j,hj,hn,_⟩ := hit (d := d) hx ea nb hb
  have ne : i ≠ j := fun e => hn (e ▸ ei)
  obtain ⟨y,hy,eb,ej⟩ := h.right (d.b j)
  obtain ⟨k,hk,h₁,h₂⟩ := hit (d := d) hx ea hy eb
  have hki : k ≠ i := by intro e; subst k; contradiction
  have hkj : k ≠ j := by intro e; subst k; contradiction
  have sub : ({k,i,j} : Finset (Fin n)) ⊆ A ∩ B := by
    intro l hl
    simp at hl
    rcases hl with rfl|rfl|rfl
    · exact hk
    · exact hi
    exact hj
  simpa [hki,hkj,ne] using card_le_card sub

/-- Only one possible survivor in the box. -/
theorem isolated (ha : Off d.a A x) (hb : Off d.b B y) (t : Fin n)
    (hz : ∀ k ∈ A ∩ B, k ≠ t → pairing (d.a k) x = 0 ∨ pairing (d.b k) y = 0) :
    K x y = (pairing (d.a t) x * pairing (d.b t) y) • d.c t := by
  funext l
  rw [← d.eval,sum_eq_single t]
  · rfl
  · intro i _ hi
    by_cases a : i ∈ A
    · by_cases b : i ∈ B
      · rcases hz i (mem_inter.mpr ⟨a,b⟩) hi with e|e <;> simp [e]
      simp [hb i b]
    simp [ha i a]
  simp

theorem corner (ha : Off d.a A x) (hb : Off d.b B y) (he : A ∩ B = {t,i,j})
    (ht : pairing (d.a t) x = 0) (hi : pairing (d.b i) y = 0) :
    K x y = (pairing (d.a j) x * pairing (d.b j) y) • d.c j := by
  apply isolated (d := d) ha hb
  intro l hl ne
  rw [he] at hl
  simp [ne] at hl
  rcases hl with rfl|rfl
  · exact .inl ht
  exact .inr hi

theorem column (ha : Off d.a A x) (hb : Off d.b B y) (t : Fin n)
    (hz : ∀ k ∈ A ∩ B, k ≠ t → pairing (d.c k) z = 0) :
    pairing (K x y) z = pairing (d.a t) x * pairing (d.b t) y * pairing (d.c t) z := by
  rw [← d.tri,sum_eq_single t]
  · intro i _ hi
    by_cases a : i ∈ A
    · by_cases b : i ∈ B
      · simp [hz i (mem_inter.mpr ⟨a,b⟩) hi]
      simp [hb i b]
    simp [ha i a]
  simp

theorem tri_two (h : Box d A B) (hc : (A ∩ B).card ≤ 3) (ht : t ∈ A ∩ B) :
    ∃ i j, i ≠ j ∧ i ≠ t ∧ j ≠ t ∧ A ∩ B = {t,i,j} := by
  have := h.lower
  obtain ⟨i,j,ne,e⟩ := card_eq_two.mp
    (show ((A ∩ B).erase t).card = 2 by rw [card_erase_of_mem ht]; omega)
  have mi : i ∈ (A ∩ B).erase t := by rw [e]; simp
  have mj : j ∈ (A ∩ B).erase t := by rw [e]; simp
  exact ⟨i,j,ne,(mem_erase.mp mi).1,(mem_erase.mp mj).1,by rw [← e,insert_erase ht]⟩

end QuaternionComplexity.H
