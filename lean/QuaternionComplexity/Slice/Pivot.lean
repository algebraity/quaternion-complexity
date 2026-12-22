import QuaternionComplexity.Shape.Solution

/-! A four-by-four slice with one distinguished rank-one summand
gives a five-by-five matrix of the same rank bound. Elimination
decreases that bound by one, including in singular cases. -/
namespace QuaternionComplexity.Slice
open Imag Finset

abbrev Idx := Option (Fin 4)
abbrev Grid := Idx → Idx → K
abbrev Mat := Fin 4 → Fin 4 → K

def Thin (k : ℕ) (M : Grid) :=
  ∃ (I : Type) (J : Finset I) (u v : I → Idx → K), J.card ≤ k ∧
    ∀ i j, M i j = ∑ t ∈ J, u t i * v t j

def pivot (M : Grid) (i j : Idx) : Grid :=
  fun r c => M r c - (M r j * M i j) * M i c

variable {k : ℕ} {M : Grid} {i j : Idx}

theorem square_one {a : K} (ha : a ≠ 0) : a*a = 1 :=
  (show ∀ a : K, a ≠ 0 → a*a = 1 by decide) a ha

theorem Thin.pivot (h : Thin (k+1) M) (nz : M i j ≠ 0) :
    Thin k (pivot M i j) := by
  classical
  obtain ⟨I,J,u,v,hJ,he⟩ := h
  obtain ⟨t,ht,hn⟩ : ∃ t ∈ J, v t j ≠ 0 := by
    by_contra! hz
    exact nz ((he i j).trans (sum_eq_zero fun a ha => by rw [hz a ha,mul_zero]))
  let A (t : I) (r : Idx) := u t r - M r j * M i j * u t i
  let B (a : I) (c : Idx) := v a c - v a j * (v t j * v t c)
  have reduce (r c) : ∑ a ∈ J, A a r * v a c = Slice.pivot M i j r c := by
    simp only [A,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,← he,Slice.pivot]
  have hz (r) : ∑ a ∈ J, A a r * v a j = 0 := by
    rw [reduce,Slice.pivot,mul_assoc,square_one nz,mul_one,sub_self]
  refine ⟨I,J.erase t,A,B,by rw [card_erase_of_mem ht];omega,?_⟩
  intro r c
  have z : B t c = 0 := by
    dsimp only [B];rw [← mul_assoc,square_one hn,one_mul,sub_self]
  have he' := add_sum_erase J (fun s => A s r * B s c) ht
  rw [z,mul_zero,zero_add] at he'
  rw [he']
  simp only [B,mul_sub,← mul_assoc,sum_sub_distrib,← sum_mul,hz,zero_mul,sub_zero,reduce]

theorem Thin.zero (h : Thin 0 M) (i j) : M i j = 0 := by
  obtain ⟨_,_,_,_,hs,he⟩ := h
  rw [he,card_eq_zero.mp (Nat.eq_zero_of_le_zero hs),sum_empty]

theorem Thin.cross (h : Thin 1 M) (i j p q : Idx) (z : M i j = 0) :
    M i q = 0 ∨ M p j = 0 := by
  by_cases e : M i q = 0
  · exact .inl e
  have hh := (h.pivot e).zero p j
  rw [Slice.pivot,z,mul_zero,sub_zero] at hh
  exact .inr hh

def border (m : Mat) (u v : W) (d : K) : Grid
  | some i, some j => m i j
  | some i, none => u i
  | none, some j => v j
  | none, none => d

/-- The border represents a prospective summand d u vᵀ. -/
theorem border_thin {I : Type} (J : Finset I) (a b : I → W) (u v : W)
    {d : K} (hn : d ≠ 0) {m : Mat}
    (hm : ∀ i j, m i j = d * u i * v j + ∑ t ∈ J, a t i * b t j) :
    Thin (J.card+1) (border m u v d) := by
  classical
  let X : Option I → Idx → K
    | none, none => d
    | none, some i => u i
    | some _, none => 0
    | some t, some i => a t i
  let Y : Option I → Idx → K
    | none, none => 1
    | none, some j => d * v j
    | some _, none => 0
    | some t, some j => b t j
  refine ⟨Option I,insert none (J.map (Function.Embedding.some)),X,Y,by simp,?_⟩
  intro i j
  rw [sum_insert (by simp),sum_map]
  cases i <;> cases j <;> simp [border,X,Y,hm,← mul_assoc,square_one hn]
  exact .inl (mul_comm _ _)

end QuaternionComplexity.Slice
