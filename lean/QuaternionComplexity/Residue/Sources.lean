import QuaternionComplexity.Residue.Cover
import QuaternionComplexity.Eleven.ProfileA

/-! Each source axis must occur among the seven normalized wires.
Thus the four dual vectors have columns that are unit multiples of
the prescribed supports. Reduction cannot erase an entry or turn two
different rows into equal ones. -/
noncomputable section
namespace QuaternionComplexity.R3
open Imag

theorem entry_eq : ∀ (i : Fin 4) (t : Tag),
    H.values (axis i) t = if col t i = 0 then 0 else 1 := by decide +kernel

theorem entry_mod (i : Fin 4) (t : Tag) :
    Mod3 (H.values (axis i) t) (col t i) := by
  rw [entry_eq]
  rcases (show ∀ j k, col j k = 0 ∨ col j k = 1 by decide +kernel) t i with e|e
  · rw [e,ite_eq_left rfl];exact Mod3.zero
  rw [e,ite_eq_right one_ne_zero];exact Mod3.one

variable {n : ℕ} {d : H.Decomp n} (A : H.Frame d.a)

theorem sources (hs : ∀ i, H.ScaledRow A.f (basis i)) :
    ∃ u : Fin 4 → W, (∀ i, Reduce (A.dual (axis i)) (u i)) ∧
      ¬ Pattern (u 0) (u 1) (u 2) (u 3) := by
  choose t c hc he using hs
  choose r hr hm using fun i => Mod3.scale (hc i)
  let u : Fin 4 → W := fun i j => r j * col (t j) i
  have ex (i j) : A.dual (axis i) j = c j * H.values (axis i) (t j) := by
    rw [← axis_pairing (A.dual (axis i)) j]
    change pairing (basis j) _ = _
    rw [he,pairing_smul_left,A.pairing_row,A.coords_dual]
  refine ⟨u,fun i j => ?_,?_⟩
  · rw [ex]
    exact (hm j).mul (entry_mod i (t j))
  have lift (i j) : A.dual (axis i) j = c j * (if u i j = 0 then 0 else 1) := by
    rw [ex,entry_eq]
    simp [u,hr j]
  have nz (i) : u i ≠ 0 := by
    intro e
    apply A.dual_ne i
    funext j; simp [lift,e]
  have ne (i j) (ij : i ≠ j) : u i ≠ u j := by
    intro e
    have eq : A.dual (axis i) = A.dual (axis j) := by funext k;rw [lift,lift,e]
    have f := congrArg A.coords eq
    rw [A.coords_dual,A.coords_dual] at f
    have h := congrFun f j
    simp [axis,ij] at h
  intro hp
  have bad : Bad (u 0) (u 1) (u 2) (u 3) :=
    ⟨⟨nz _,nz _,nz _,nz _,ne _ _ (by decide),ne _ _ (by decide),ne _ _ (by decide),
      ne _ _ (by decide),ne _ _ (by decide),ne _ _ (by decide)⟩,hp⟩
  let m (j) := r j • col (t j)
  have er (i) : u i = row (m 0) (m 1) (m 2) (m 3) i := by
    funext j;fin_cases j <;> rfl
  rw [er,er 1,er 2,er 3] at bad
  exact impossible (a := t 0) (b := t 1) (c := t 2) (d := t 3)
    (Block.signs (hr 0) (hr 1) (hr 2) (hr 3) bad)

end QuaternionComplexity.R3
