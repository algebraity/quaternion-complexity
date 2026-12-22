import QuaternionComplexity.Hom.Small
import QuaternionComplexity.Hom.Goal

/-! With at most one extra gate, every nonzero linear part
comes from an input or that single gate. -/
noncomputable section
namespace QuaternionComplexity.Hom
open Imag Finset
open scoped Classical

variable {S : Set Signal} {G P : Finset Signal} {u v w : Signal} {A : Finset ℕ}

theorem scalar_label {x : W} {c : K} (hz : label (0 : W) ∈ A) (hx : label x ∈ A) :
    label (c • x) ∈ A := by
  by_cases h : c = 0
  · rwa [h,zero_smul]
  rwa [label_smul (.inr rfl) h]

theorem extra_insert (w : Signal) (G : Finset Signal) :
    extras G ⊆ extras (insert w G) := by
  exact filter_subset_filter _ (subset_insert _ _)

theorem extra_card (hw : w ∉ G) (he : Extra w) :
    (extras (insert w G)).card = (extras G).card + 1 := by
  simp [extras,filter_insert,he,hw]

theorem Run.inputs (h : Run S G P) (i) : input i ∈ S := by
  induction h with
  | start => exact ⟨_,rfl⟩
  | gate _ _ _ _ _ ih | mul _ _ _ ih => exact Set.mem_insert_of_mem _ ih

theorem Run.nonzero (h : Run S G P) (hu : u ∈ S) (hl : u.1 ≠ 0) :
    (∃ i, u = input i) ∨ u ∈ extras G := by
  rcases h.split hu with hi|hg|hp
  · exact .inl hi
  · exact .inr (mem_filter.mpr ⟨hg,by rintro ⟨_,e⟩;exact hl e.lin⟩)
  obtain ⟨_,_,_,_,rfl⟩ := h.factor hp
  exact (hl rfl).elim

theorem Run.initial (h : Run S G P) (he : (extras G).card = 0) (hu : u ∈ S) :
    label (L u) ∈ axes := by
  by_cases hl : u.1 = 0
  · rw [L_zero hl];exact zero_in
  rcases h.nonzero hu hl with ⟨i,rfl⟩|hm
  · rw [(input_eq i).1];exact axis_in i
  simp [card_eq_zero.mp he] at hm

theorem Run.narrow (h : Run S G P) (hk : (extras G).card ≤ 1) (hu : u ∈ S) :
    label (L u) ∈ Hom.narrow := by
  induction h generalizing u with
  | start =>
    obtain ⟨i,rfl⟩ := hu
    rw [(input_eq i).1]
    exact axes_narrow (axis_in i)
  | mul _ _ _ ih =>
    rcases Set.mem_insert_iff.mp hu with rfl|hu
    · rw [L_zero (u := times _ _) rfl];exact axes_narrow zero_in
    exact ih hk hu
  | @gate S G P x y a b h hx hy ha hb ih =>
    have hk' := (card_le_card (extra_insert _ _)).trans hk
    rcases Set.mem_insert_iff.mp hu with rfl|hu
    · by_cases fresh : a • x + b • y ∈ G
      · exact ih hk' (h.gates _ fresh)
      by_cases he : Extra (a • x + b • y)
      · rw [extra_card fresh he] at hk
        have z : (extras G).card = 0 := by omega
        obtain ⟨_,hn,ea⟩ := Mod3.scale ha
        obtain ⟨_,hm,eb⟩ := Mod3.scale hb
        rw [(red_mix (h.reds hx) (h.reds hy) ea eb).1]
        exact two_axes (scalar_label zero_in (h.initial z hx)) (scalar_label zero_in (h.initial z hy))
      obtain ⟨j,t⟩ := not_not.mp he
      rw [L_zero t.lin]
      exact axes_narrow zero_in
    exact ih hk' hu

def Slot (S : Set Signal) (x : W) :=
  label x ∈ narrow ∧ (x = 0 ∨ ∃ w ∈ S, L w = x) ∧
    ∀ w ∈ S, label (L w) ∈ insert (label x) axes

theorem Run.slot (h : Run S G P) (hk : (extras G).card ≤ 1) : ∃ x, Slot S x := by
  by_cases z : (extras G).card = 0
  · exact ⟨0,axes_narrow zero_in,.inl rfl,fun _ hw => mem_insert_of_mem (h.initial z hw)⟩
  obtain ⟨w,hw⟩ := card_eq_one.mp (show (extras G).card = 1 by omega)
  have he : w ∈ extras G := by rw [hw];simp
  have hs := h.gates _ (mem_filter.mp he).1
  refine ⟨L w,h.narrow hk hs,.inr ⟨_,hs,rfl⟩,fun v hv => ?_⟩
  by_cases t : v.1 = 0
  · rw [L_zero t];exact mem_insert_of_mem zero_in
  rcases h.nonzero hv t with ⟨i,rfl⟩|h'
  · rw [(input_eq i).1];exact mem_insert_of_mem (axis_in i)
  rw [mem_singleton.mp (hw ▸ h' : v ∈ ({w} : Finset Signal))]
  exact mem_insert_self _ _

end QuaternionComplexity.Hom
