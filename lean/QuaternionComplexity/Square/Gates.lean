import QuaternionComplexity.Square.Factor

/-! Up to two gates outside the real-part merges, the only possible
linear parts are multiples of coordinates and multiples of one common form.
A product positive on the scalar axis is then nonnegative on the pure
subspace. This separates the two Pareto points without a gate search. -/
noncomputable section
namespace QuaternionComplexity.Sq
open MvPolynomial Finset
open scoped Classical

variable {m : ℕ} {S : Set (Pol 4)} {G P : Finset (Pol 4)} {e f u v : Pol 4}

def Coord (u : Pol 4) := ∃ (i : Fin 4) (c : ℚ), ∀ x, lin u x = c * x i
def OnLine (f u : Pol 4) := ∃ b : ℚ, lin u = b • lin f
def Allowed (f u : Pol 4) := (Coord u ∧ zeroOn u) ∨ OnLine f u

theorem Scaled.coord (h : Scaled e) : Coord e := by
  obtain ⟨i,c,_,_,rfl⟩ := h
  exact ⟨i,c,fun x => by simp⟩

theorem Allowed.line (h : Allowed f u) (hu : ¬zeroOn u) : OnLine f u :=
  h.resolve_left (fun h => hu h.2)

theorem permitted (t : Ledger zeroOn m S G P) (hs : Scaled e)
    (hg : ∀ w ∈ G, w = e ∨ w = f) : ∀ w ∈ S, Allowed f w := by
  induction t with
  | start =>
    rintro _ ⟨i,rfl⟩
    exact .inl ⟨⟨i,1,fun _ => by simp⟩,fun _ _ => by simp⟩
  | gate a b _ _ _ _ ih =>
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl|hw
    · rcases hg _ (mem_insert_self _ _) with h|h
      · rw [h]
        exact .inl ⟨hs.coord,hs.killed⟩
      rw [h]
      exact .inr ⟨1,by simp⟩
    exact ih (fun w h => hg w (mem_insert_of_mem h)) w hw
  | merge a b _ hu hv nu nv _ ih =>
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl|hw
    · obtain ⟨c,hc⟩ := (ih hg _ hu).line nu
      obtain ⟨d,hd⟩ := (ih hg _ hv).line nv
      exact .inr ⟨a*c+b*d,by rw [mix,lin_add,lin_scale,lin_scale,hc,hd,smul_smul,
        smul_smul,add_smul]⟩
    exact ih hg w hw
  | mul t hu hv ih =>
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl|hw
    · exact .inr ⟨0,by rw [lin_mul (t.cc hu) (t.cc hv),zero_smul]⟩
    exact ih hg w hw

theorem Coord.axis_uniq (h : Coord u) {i j : Fin 4}
    (hi : lin u (axis i) ≠ 0) (hj : lin u (axis j) ≠ 0) : i = j := by
  obtain ⟨k,c,hc⟩ := h
  simp [hc,axis,mul_ite] at hi hj
  exact hi.1.trans hj.1.symm

theorem gate_lower (t : Ledger zeroOn m S G P) (h : Outputs S) : 4 ≤ G.card + m := by
  by_contra! hl
  have hm := merges t h
  obtain ⟨e,he,hs⟩ := scaled_gate t h (by omega)
  have hpos : 0 < G.card := card_pos.mpr ⟨e,he⟩
  have hc (w) (hw : w ∈ S) : Coord w := by
    have ha := permitted (f := e) t hs (fun w hw =>
      .inl (card_le_one.mp (by omega : G.card ≤ 1) w hw e he)) w hw
    rcases ha with ⟨hw,_⟩|⟨b,hb⟩
    · exact hw
    obtain ⟨i,c,hi⟩ := hs.coord
    exact ⟨i,b*c,fun x => by rw [hb,Pi.smul_apply,smul_eq_mul,hi,mul_assoc]⟩
  obtain ⟨L,hL,hcard,hleaf⟩ := t.leaves (test := test) (fun _ hz => hz) h.re
  have hit (i : Fin 4) : ∃ w : L, quad w.val (axis i) ≠ 0 := by
    by_contra! hall
    apply real_axis_ne i
    rw [← quad_re]
    exact hleaf _ (test_axis i) (fun w hw => hall ⟨w,hw⟩)
  choose w hw using hit
  have hinj : Function.Injective w := by
    intro i j hij
    obtain ⟨u,hu,v,hv,hprod⟩ := t.factor (hL (w j).property)
    have hi := hw i
    have hj := hw j
    rw [hij] at hi
    rw [hprod,quad_mul (t.cc hu) (t.cc hv)] at hi hj
    exact (hc u hu).axis_uniq (left_ne_zero_of_mul hi) (left_ne_zero_of_mul hj)
  have h4 := Fintype.card_le_of_injective w hinj
  simp only [Fintype.card_fin,Fintype.card_coe] at h4
  omega

end QuaternionComplexity.Sq
