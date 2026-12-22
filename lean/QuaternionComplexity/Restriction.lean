import QuaternionComplexity.Rank

/-! Slicing a bilinear formula. The second lemma uses a basis dual to
the remaining factors when the dimension count is tight. -/
namespace QuaternionComplexity
open Finset

variable {I J D n : ℕ} {ι : Type*} [Fintype ι] {F : Type*} [Field F]
    {f : Vec I F → Vec J F → Vec D F}

theorem pairing_comm (x y : Vec n F) : pairing x y = pairing y x := by
  simp [pairing,mul_comm]

@[simp] theorem pairing_smul_left (a : F) (x y : Vec n F) :
    pairing (a • x) y = a * pairing x y := by
  rw [pairing_comm,← innerLin_apply,map_smul,smul_eq_mul,innerLin_apply,pairing_comm y x]

@[simp] theorem pairing_smul_right (a : F) (x y : Vec n F) :
    pairing x (a • y) = a * pairing x y := (innerLin x).map_smul a y

theorem Formula.vanish (d : Formula f n) (x : Vec I F) (y : Vec J F)
    (h : ∀ t, pairing (d.a t) x = 0 ∨ pairing (d.b t) y = 0) : f x y = 0 := by
  funext k
  rw [← d.eval]
  exact sum_eq_zero (fun t _ => by rcases h t with h|h <;> simp [h])

theorem Formula.tri (d : Formula f n) (x y z) :
    ∑ t, pairing (d.a t) x * pairing (d.b t) y * pairing (d.c t) z =
      pairing (f x y) z := by
  change ∑ t, pairing (d.a t) x * pairing (d.b t) y * (∑ k, d.c t k * z k) =
    ∑ k, f x y k * z k
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← d.eval, Finset.sum_mul]
  exact sum_congr rfl (fun _ _ => by simp only [mul_assoc])

def Formula.cycle (d : Formula f n) {g : Vec J F → Vec D F → Vec I F}
    (h : ∀ x y z, pairing (f x y) z = pairing (g y z) x) : Formula g n where
  a := d.b
  b := d.c
  c := d.a
  eval y z k := by
    have e := (d.tri (axis k) y z).trans (h _ _ _)
    simp only [pairing_axis] at e
    rw [← e]
    exact sum_congr rfl (fun _ _ => by ring)

theorem excess_of_single (b : ι → Vec n F) (u : Vec n F)
    (ker : ∀ y, (∀ t, pairing (b t) y = 0) → y = 0)
    (single : ∀ i : ι, ∀ y, (∀ j, j ≠ i → pairing (b j) y = 0) → pairing u y = 0)
    (hu : u ≠ 0) : n < Fintype.card ι := by
  classical
  by_contra! hle
  have he := le_antisymm (rank_of_pairings b ker) hle
  let L := LinearMap.pi (fun i => innerLin (b i))
  have inj : Function.Injective L := LinearMap.ker_eq_bot.mp
    (LinearMap.ker_eq_bot'.mpr (fun y hy => ker y (fun i => congrFun hy i)))
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Vec,he])).mp inj
  choose v hv using fun i : ι => hs (fun j => if i = j then 1 else 0)
  have hz (i) : innerLin u (v i) = 0 :=
    single i (v i) (fun j h => by
      change L (v i) j = 0
      simp [hv,Ne.symm h])
  apply hu
  funext k
  have rep : (axis k : Vec n F) = ∑ i, L (axis k) i • v i := by
    apply inj
    rw [map_sum]
    funext j
    simp [Finset.sum_apply,hv,mul_ite]
  change u k = 0
  rw [← pairing_axis u k,← innerLin_apply,rep,map_sum]
  simp [hz]

end QuaternionComplexity
