import QuaternionComplexity.Eight.Normal

/-! A pair on each side with equal normalized coordinate can be
cancelled by a common slice. This leaves a second tight four-set. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset

structure Duo where
  i : I8
  j : I8
  ne : i ≠ j

def Duo.ids (e : Duo) : S8 := {e.i,e.j}
theorem Duo.card (e : Duo) : e.ids.card = 2 := by simp [ids,e.ne]
theorem Duo.fst (e : Duo) : e.i ∈ e.ids := by simp [ids]
theorem Duo.snd (e : Duo) : e.j ∈ e.ids := by simp [ids]

def Duo.level (e : Duo) (d : Decomp 8) (p r : V) (a : ℚ) :=
  ∀ i ∈ e.ids, pairing (d.a i) r = a * pairing (d.a i) p

def Duo.slope (e : Duo) (d : Decomp 8) (p r : V) :=
  pairing (d.a e.i) r / pairing (d.a e.i) p

structure Cover8 (A : S8) (e f : Duo) : Prop where
  eq : A = e.ids ∪ f.ids
  dis : Disjoint e.ids f.ids

variable {d : Decomp 8} {p q r s : V} {A : S8} {e f g k : Duo} {a b : ℚ}

namespace Cover8

theorem build (hc : A.card = 4) (he : e.ids ⊆ A) (hf : f.ids ⊆ A)
    (hd : Disjoint e.ids f.ids) : Cover8 A e f := by
  refine ⟨(eq_of_subset_of_card_le (union_subset he hf) ?_).symm,hd⟩
  rw [card_union_of_disjoint hd,e.card,f.card,hc]

theorem extend (hc : A.card = 4) (he : e.ids ⊆ A) : ∃ f, Cover8 A e f := by
  obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp
    (show (A \ e.ids).card = 2 by rw [card_sdiff_of_subset he,hc,e.card])
  refine ⟨⟨i,j,ne⟩,?_⟩
  constructor
  · change A = e.ids ∪ {i,j}
    rw [← eq,union_sdiff_of_subset he]
  change Disjoint e.ids {i,j}
  rw [← eq]
  exact disjoint_sdiff_self_right

theorem swap (h : Cover8 A e f) : Cover8 A f e :=
  ⟨h.eq.trans (union_comm _ _),h.dis.symm⟩

theorem sub (h : Cover8 A e f) : e.ids ⊆ A := h.eq.symm ▸ subset_union_left

end Cover8

def cut8 (p q r : V) (a b : ℚ) := r - a • p - b • q

theorem cut8_swap (p q r : V) (a b : ℚ) :
    cut8 p q r a b = cut8 q p r b a := sub_right_comm _ _ _

theorem cut8_eval (p q r : V) (a b : ℚ) (x : V) :
    pairing x (cut8 p q r a b) = pairing x r - a * pairing x p - b * pairing x q := by
  simp [cut8,pairing_sub_right]

theorem Quad.cut (h : Quad p q r s) (a b : ℚ) : cut8 p q r a b ≠ 0 := by
  intro he
  have hh := cut8_eval p q r a b r
  rw [he,pairing_zero,flip h.pr,flip h.qr,mul_zero,mul_zero,sub_zero,sub_zero] at hh
  exact pairing_self_ne h.nr hh.symm

theorem Halves.out (h : Halves d p q A) {i} (hi : i ∈ A) :
    pairing (d.a i) q = 0 := h.second.off i (by simpa using hi)

theorem Halves.simple (h : Halves d p q A) {i} (hi : i ∈ A) (r) (a b : ℚ) :
    pairing (d.a i) (cut8 p q r a b) = pairing (d.a i) r - a * pairing (d.a i) p := by
  rw [cut8_eval,h.out hi,mul_zero,sub_zero]

theorem Halves.cancel_pair (h : Halves d p q A) (f₀ : Quad p q r s)
    (l : Cover8 A e f) (m : Cover8 Aᶜ g k)
    (he : e.level d p r a) (hg : g.level d q r b) :
    Tight d (cut8 p q r a b) (f.ids ∪ k.ids) := by
  refine tight8 (f₀.cut a b) (card_union_le _ _ |>.trans (by rw [f.card,k.card])) ?_
  intro i hi
  by_cases hi' : i ∈ A
  · have hi'' := hi'
    rw [l.eq] at hi''
    rw [h.simple hi',he i ((mem_union.mp hi'').resolve_right (fun h => hi (mem_union_left _ h))),
      sub_self]
  have hu := mem_compl.mpr hi'
  have hv := hu
  rw [m.eq] at hv
  rw [cut8_swap,h.swap.simple hu,
    hg i ((mem_union.mp hv).resolve_right (fun h => hi (mem_union_right _ h))),sub_self]

theorem Halves.diff (h : Halves d p q A) (f₀ : Quad p q r s)
    (l : Cover8 A e f) (m : Cover8 Aᶜ g k)
    (he : e.level d p r a) {a' : ℚ} (hf : f.level d p r a') (hg : g.level d q r b) :
    a ≠ a' := by
  intro eq
  subst a'
  have ht := h.cancel_pair f₀ l m he hg
  apply (ht.active (mem_union_left _ f.fst)).1
  rw [h.simple (l.swap.sub f.fst),hf _ f.fst,sub_self]

end QuaternionComplexity.H
