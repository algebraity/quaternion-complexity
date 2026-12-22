import QuaternionComplexity.Hom.License
import QuaternionComplexity.Hom.Order

/-! Take the three diagonal entries in the order they first appear.
Each is a gate on two products or earlier target entries. -/
noncomputable section
namespace QuaternionComplexity.Hom
open Imag Finset

variable {S : Set Signal} {G P : Finset Signal}

theorem Tight.early (t : Tight S G P) (U : Finset (Fin 3)) (hu : U.Nonempty) :
    ∃ d ∈ U, ∃ m ∈ recipes d, License (lineSet G) U m := by
  obtain ⟨j,hj⟩ := hu
  obtain ⟨w,hw,hw'⟩ := t.outputs (corner j)
  have ex : ∃ w ∈ S, ¬Avoids (U.image corner) w :=
    ⟨w,hw,fun e => e _ (mem_image_of_mem corner hj) hw'⟩
  obtain ⟨u,hx,v,hy,a,b,ha,hb,ox,oy,hit⟩ := t.run.first _ ex
  unfold Avoids at hit
  push Not at hit
  obtain ⟨k,hk,showing⟩ := hit
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hk
  obtain ⟨x,y⟩ := t.no_cancel hx hy ha hb showing
  obtain ⟨s,ns,es⟩ := Mod3.scale ha
  obtain ⟨z,nz,ez⟩ := Mod3.scale hb
  have eq := (red_mix (t.run.reds hx) (t.run.reds hy) es ez).2
  refine ⟨d,hd,?_⟩
  rcases showing.reduced with e|e
  · exact (t.allowOperand hx x ox ns).result (t.allowOperand hy y oy nz) hd (eq.symm.trans e)
  apply (t.allowOperand hx x ox (neg_ne_zero.mpr ns)).result
    (t.allowOperand hy y oy (neg_ne_zero.mpr nz)) hd
  rw [neg_smul,neg_smul,← neg_add,← eq,e,neg_neg]

theorem Tight.impossible (t : Tight S G P) : False := by
  obtain ⟨i,_,a,ha,la⟩ := t.early univ univ_nonempty
  let V := (univ : Finset (Fin 3)).erase i
  have v : V.card = 2 := by simp [V]
  obtain ⟨j,hj,b,hb,lb⟩ := t.early V (card_pos.mp (by omega))
  have w : (V.erase j).card = 1 := by rw [card_erase_of_mem hj,v]
  obtain ⟨k,hk,c,hc,lc⟩ := t.early (V.erase j) (card_pos.mp (by omega))
  have ji := (mem_erase.mp hj).1
  obtain ⟨kj,kv⟩ := mem_erase.mp hk
  have ki := (mem_erase.mp kv).1
  have check := checked_order i j k (Ne.symm ji) (Ne.symm ki) (Ne.symm kj)
  simp only [testOrder,List.all_eq_true,Bool.or_eq_true] at check
  have step := ((check _ ha).resolve_left
    (not_or.mpr ⟨la.skips j (mem_univ _),la.skips k (mem_univ _)⟩)) b hb
  have bound : (lineSet G).card ≤ 10 := (lineSet_bound G).trans (Nat.add_le_add_left t.spare 5)
  rcases step with early|step
  · apply obstruction_sound t.run.lines bound (early.resolve_left (lb.skips k kv))
    intro u hu e
    exact (bit_or.mp e).elim (la.has u hu) (lb.has u hu)
  apply obstruction_sound t.run.lines bound (step c hc)
  intro u hu e
  rw [bit_or,bit_or] at e
  exact e.elim (fun z => z.elim (la.has u hu) (lb.has u hu)) (lc.has u hu)

theorem fifteen (h : Run S G P) (o : Outputs S) (hp : P.card ≤ 9) : 15 ≤ G.card := by
  by_contra! he
  have := h.extra_count o
  exact (show Tight S G P from ⟨h,o,hp,by omega⟩).impossible

end QuaternionComplexity.Hom
