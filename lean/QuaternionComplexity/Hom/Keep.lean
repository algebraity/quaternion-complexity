import QuaternionComplexity.Hom.Tiny

/-! All projected square coefficients and all possible products of
available linear parts can be supplied by a small linear computation. -/
noncomputable section
namespace QuaternionComplexity.Hom
open Imag Finset
open scoped Classical

structure Keep (S : Set Signal) (A : Finset ℕ) : Prop where
  built : Built A
  diag : ∀ w ∈ S, label (D w) ∈ A
  prod : ∀ u ∈ S, ∀ v ∈ S, label (plain (L u) (L v)) ∈ A

variable {S : Set Signal} {A B : Finset ℕ} {u v w : Signal} {x : W}

theorem Keep.base : Keep (Set.range input) axes where
  built := .base
  diag := by
    rintro _ ⟨i,rfl⟩
    rw [(input_eq i).2]
    exact zero_in
  prod := by
    rintro _ ⟨i,rfl⟩ v _
    rw [(input_eq i).1]
    exact plain_axis _ (axis_in i)

theorem Keep.grow (h : Keep S A) (b : Built B) (hab : A ⊆ B)
    (hd : label (D w) ∈ B) (hs : label (plain (L w) (L w)) ∈ B)
    (hp : ∀ u ∈ S, label (plain (L u) (L w)) ∈ B) : Keep (insert w S) B where
  built := b
  diag := by
    intro v hv
    rcases Set.mem_insert_iff.mp hv with rfl|hv
    · exact hd
    exact hab (h.diag _ hv)
  prod := by
    intro u hu v hv
    rcases Set.mem_insert_iff.mp hu with rfl|hu'
    · rcases Set.mem_insert_iff.mp hv with rfl|hv'
      · exact hs
      rw [plain_swap];exact hp _ hv'
    rcases Set.mem_insert_iff.mp hv with rfl|hv'
    · exact hp _ hu'
    exact hab (h.prod _ hu' _ hv')

def Old (S : Set Signal) (x : W) := x = 0 ∨ ∃ t ∈ S, label x = label (L t)

theorem Keep.old (h : Keep S A) (b : Built B) (hab : A ⊆ B) (hd : label (D w) ∈ B)
    (ho : Old S (L w)) : Keep (insert w S) B := by
  rcases ho with e|⟨t,ht,he⟩
  · apply h.grow b hab hd
    · exact b.axes_sub (plain_axis _ (e.symm ▸ zero_in))
    intro u _
    rw [plain_swap]
    exact b.axes_sub (plain_axis _ (e.symm ▸ zero_in))
  apply h.grow b hab hd
  · rw [square_label he];exact hab (h.prod _ ht _ ht)
  intro u hu
  rw [plain_swap,plain_label he]
  exact hab (h.prod _ ht _ hu)

theorem Keep.slot (h : Keep S A) (hx : Slot S x) :
    label (plain x x) ∈ A ∧ ∀ v ∈ S, label (plain x (L v)) ∈ A := by
  rcases hx.2.1 with rfl|⟨_,hw,rfl⟩
  · exact ⟨h.built.axes_sub (plain_axis _ zero_in),fun _ _ =>
      h.built.axes_sub (plain_axis _ zero_in)⟩
  exact ⟨h.prod _ hw _ hw,h.prod _ hw⟩

theorem Keep.new_axis (h : Keep S A) (hx : Slot S x)
    {i : Fin 4} {a b : K} (hb : b ≠ 0) (hv : v ∈ S)
    (hl : L w = a • axis i + b • L v) (hd : label (D w) ∈ A) :
    ∃ B, Keep (insert w S) B ∧ A ⊆ B ∧ B.card ≤ A.card+1 := by
  obtain ⟨hs,hp⟩ := h.slot hx
  have sub : insert (label (plain x x)) axes ⊆ A := insert_subset hs h.built.axes_sub
  have zero : label (0 : W) ∈ insert (label x) axes := mem_insert_of_mem zero_in
  have f := few hx.1
    (u := a • axis i) (v := b • L v)
    (scalar_label zero (mem_insert_of_mem (axis_in i))) (scalar_label zero (hx.2.2 _ hv))
  rw [← hl] at f
  have both : ∃ B, Built B ∧ A ⊆ B ∧ B.card ≤ A.card + 1 ∧
      label (plain (L w) (L w)) ∈ B ∧ label (plain x (L w)) ∈ B := by
    rcases f with first|second
    · have he : label (plain (b • L v) (b • L v)) ∈ A := by
        rw [square_label (label_smul (.inr rfl) hb (L v))]
        exact h.prod _ hv _ hv
      obtain ⟨B,t,u,k,m⟩ := h.built.squares _ i a he
      rw [← hl] at m
      exact ⟨B,t,u,k,m,u (sub first)⟩
    have eq : plain x (L w) = a • plain (axis i) x + b • plain x (L v) := by
      rw [hl]
      funext j
      simp [plain]
      ring
    obtain ⟨B,t,u,k,m⟩ := h.built.extend (h.built.axes_sub (plain_axis x (axis_in i)))
      (hp _ hv) a b
    rw [← eq] at m
    exact ⟨B,t,u,k,u (sub second),m⟩
  obtain ⟨B,t,u,k,m,n⟩ := both
  refine ⟨B,h.grow t u (u hd) m ?_,u,k⟩
  intro z hz
  rcases mem_insert.mp (hx.2.2 z hz) with e|he
  · rwa [plain_label e]
  exact t.axes_sub (plain_axis _ he)

end QuaternionComplexity.Hom
