import QuaternionComplexity.Eleven.Disconnected

/-! A three-gate stage can be read as a chain of three triples, with
one node shared at each join. First rule out a common hub. -/
noncomputable section
namespace QuaternionComplexity

theorem Scale.inv {a : ℚ} (h : Scale a) : Scale a⁻¹ := by
  induction h with
  | weight w =>
    cases w with
    | pos => simpa [Weight.act] using Scale.one
    | neg => simpa [Weight.act] using Scale.weight .neg
    | twice => simpa [Weight.act] using Scale.weight .half
    | negTwice => simpa [Weight.act] using Scale.weight .negHalf
    | half => simpa [Weight.act] using Scale.weight .twice
    | negHalf => simpa [Weight.act] using Scale.weight .negTwice
  | mul _ _ h k => rw [mul_inv_rev]; exact k.mul h

theorem Scale.neg {a : ℚ} (h : Scale a) : Scale (-a) := by
  simpa [Weight.act] using (Scale.weight .neg).mul h

namespace H
open Finset

variable {n g : ℕ} {d : Decomp n} {u v w p q r s x : V} {S : Set V}

theorem Mix.flip (h : Mix u v w) : Mix w v u := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h.eqn
  refine ⟨a⁻¹,-(a⁻¹*b),ha.inv,(ha.inv.mul hb).neg,?_⟩
  rw [smul_add,inv_smul_smul₀ ha.ne,neg_smul,mul_smul,add_neg_cancel_right]

def Trio (p q r x : V) := x = p ∨ x = q ∨ x = r

theorem Mix.focus (h : Mix u v w) (he : Trio u v w x) :
    ∃ a b, Mix a b x ∧ ∀ t, Trio u v w t → Trio a b x t := by
  rcases he with rfl|rfl|rfl
  · refine ⟨_,_,h.flip,?_⟩
    unfold Trio; tauto
  · refine ⟨_,_,h.swap.flip,?_⟩
    unfold Trio; tauto
  exact ⟨_,_,h,fun _ => id⟩

def Chain (S : Set V) := ∃ a b c d p q z : V,
  Mix a b p ∧ Mix c d q ∧ Mix p q z ∧
  ∀ x ∈ S, Trio a b p x ∨ Trio c d q x ∨ x = z

def Hub (S : Set V) := ∃ a b c d u v z : V,
  Mix a b z ∧ Mix c d z ∧ Mix u v z ∧
  ∀ x ∈ S, Trio a b z x ∨ Trio c d z x ∨ Trio u v z x

theorem Mix.inside {m : ℕ} {U : Fin m → V} (h : Mix u v w)
    (hu : Inside U u) (hw : Inside U w) (hx : Trio u v w x) : Inside U x := by
  rcases hx with rfl|rfl|rfl
  · exact hu
  · exact h.swap.flip.closed hw hu
  exact hw

namespace Bank
variable (B : Bank d g)

theorem no_hub (hn : n = 11) (h : Hub B.nodes) : False := by
  classical
  obtain ⟨a,b,c,f,u,v,z,h₁,h₂,h₃,cover⟩ := h
  let off (p q : V) := univ.filter (fun i => ¬Three z p q (B.wire i))
  have lower (p q : V) : 4 ≤ (off p q).card := by
    let T := univ.filter (fun i => Three z p q (B.wire i))
    have hc := left_cap d ![z,p,q] T (by
      intro i hi
      obtain ⟨k,e⟩ := B.repr i
      rw [e]
      exact Inside.scale ((mem_filter.mp hi).2 : Three z p q (B.wire i)) k)
    have he : T.card + (off p q).card = n := by
      simpa only [card_univ,Fintype.card_fin] using
        card_filter_add_card_filter_not (s := univ) (fun i => Three z p q (B.wire i))
    change T.card + 4 ≤ n at hc
    omega
  have label (i : Fin n) :
      (i ∉ off a c ∧ i ∉ off a u) ∨ (i ∉ off a c ∧ i ∉ off c u) ∨
        (i ∉ off a u ∧ i ∉ off c u) := by
    simp only [off,mem_filter,mem_univ,true_and,not_not]
    rcases cover _ (B.mem i) with h|h|h
    · exact .inl ⟨h₁.inside (Inside.elem _ 1) (Inside.elem _ 0) h,
        h₁.inside (Inside.elem _ 1) (Inside.elem _ 0) h⟩
    · exact .inr (.inl ⟨h₂.inside (Inside.elem _ 2) (Inside.elem _ 0) h,
        h₂.inside (Inside.elem _ 1) (Inside.elem _ 0) h⟩)
    exact .inr (.inr ⟨h₃.inside (Inside.elem _ 2) (Inside.elem _ 0) h,
      h₃.inside (Inside.elem _ 2) (Inside.elem _ 0) h⟩)
  have ab : Disjoint (off a c) (off a u) := disjoint_left.mpr (by
    intro i hi hj; have := label i; tauto)
  have abc : Disjoint (off a c ∪ off a u) (off c u) := disjoint_left.mpr (by
    intro i hi hj; have := label i; rw [mem_union] at hi; tauto)
  have hh := card_le_univ (off a c ∪ off a u ∪ off c u)
  rw [card_union_of_disjoint abc,card_union_of_disjoint ab,Fintype.card_fin] at hh
  have := lower a c
  have := lower a u
  have := lower c u
  omega

end Bank
end H
end QuaternionComplexity
