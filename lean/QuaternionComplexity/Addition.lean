import QuaternionComplexity.Ledger
import QuaternionComplexity.Dot
import QuaternionComplexity.Witness.Add4

namespace QuaternionComplexity
open MvPolynomial

def conjugate : Program 4 4 0 0 where
  steps := Net.start
  ports := ![(false,0),(true,1),(true,2),(true,3)]

theorem conjugation_front (F : Type*) [Field F] :
    IsFront (GeneralAt (conjQ (F := F))) [(0,0)] := by
  refine front_single ⟨conjugate,?_⟩ (by simp)
  intro x
  funext k
  fin_cases k <;> rfl

noncomputable section
private def addPoly (i : Fin 4) : Pol 8 := X (i.castAdd 4) + X (i.natAdd 4)

private theorem add_mem {S : Set (Pol 8)} {m : ℕ} {G P : Finset (Pol 8)}
    (t : Ledger (fun _ => True) m S G P) (i : Fin 4) (hi : Out S (addPoly i)) :
    ∃ u : G, u.val = addPoly i ∨ u.val = -addPoly i := by
  let v : Vec 8 ℚ := fun _ => 1
  have e : lin (addPoly i) v = 2 := by
    unfold addPoly
    rw [lin_add,Pi.add_apply,lin_X,lin_X]
    norm_num [v]
  rcases hi with hi|hi
  · refine ⟨⟨_, t.must_gate hi trivial ?_ ?_⟩,.inl rfl⟩
    · intro h
      rw [h] at e
      norm_num at e
    · intro j h
      rw [h,lin_X] at e
      norm_num [v] at e
  · refine ⟨⟨_, t.must_gate hi trivial ?_ ?_⟩,.inr rfl⟩
    · intro h
      have hh := congrFun h v
      rw [lin_neg,Pi.neg_apply,e] at hh
      norm_num at hh
    · intro j h
      have hh := congrArg (fun u : Pol 8 => lin u v) h
      change lin (-addPoly i) v = lin (X j) v at hh
      rw [lin_neg,Pi.neg_apply,e,lin_X] at hh
      norm_num [v] at hh

private theorem add_sep {i j : Fin 4} (h : i ≠ j) {u : Pol 8}
    (hi : u = addPoly i ∨ u = -addPoly i)
    (hj : u = addPoly j ∨ u = -addPoly j) : False := by
  let f : Fin 8 → ℚ := axis (i.castAdd 4)
  have e : eval f (addPoly i) = 1 ∧ eval f (addPoly j) = 0 := by
    simp [addPoly, f, axis, h, Fin.ext_iff, Fin.val_inj]
    omega
  rcases hi with rfl|rfl <;> rcases hj with h'|h' <;>
    have hh := congrArg (eval f) h' <;> norm_num [e.1,e.2] at hh

theorem addition_bounds {F : Type*} [Field F] [CharZero F] {p g : ℕ}
    (h : GeneralAt (add (F := F)) p g) : 4 ≤ g := by
  obtain ⟨_,t,ho⟩ := h.trace addPoly (by intro x i; simp [addPoly,add])
  obtain ⟨_,G,_,l,hg,_⟩ := t.ledger (fun _ => True)
  choose f hf using fun i => add_mem l i (ho i)
  have hinj : Function.Injective f := by
    intro i j h'
    by_contra hn
    apply add_sep hn (hf i)
    rw [h']
    exact hf j
  have hb := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin, Fintype.card_coe] at hb
  omega

theorem addition_front (F : Type*) [Field F] [CharZero F] :
    IsFront (GeneralAt (add (F := F))) [(0,4)] :=
  front_single (Witness.add4_attains F) (fun _ _ h => ⟨Nat.zero_le _,addition_bounds h⟩)

end
end QuaternionComplexity
