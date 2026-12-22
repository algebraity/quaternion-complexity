import QuaternionComplexity.Rot.Samples

/-! At the minimum of nine products at least one coordinate square
must be absent. All four together would be dependent on the sphere. -/
namespace QuaternionComplexity.Rot
open Finset
open scoped Classical

def sq (i : Fin 4) : Wire := fun x => x i * x i

def Has (P : Finset Wire) (i : Fin 4) :=
  ∃ u ∈ P, ∃ c : ℚ, c ≠ 0 ∧ u = c • sq i

theorem score_smul (a : ℚ) (u : Wire) : score (a • u) = a • score u := by
  simpa only [zero_smul,add_zero] using score_add a 0 u u

theorem sq_sum : score (sq 0) + score (sq 1) + score (sq 2) + score (sq 3) = 0 := by
  have add (u v : Wire) : score u + score v = score (u+v) := by
    simpa only [one_smul] using (score_add 1 1 u v).symm
  rw [add,add,add]
  have e (x : V) (hx : sphere x) : (sq 0 + sq 1 + sq 2 + sq 3) x = 1 := by
    simpa [sphere,pairing,sq,Fin.sum_univ_succ,add_assoc] using hx
  rw [← score_const 1]
  funext j
  apply sum_congr rfl
  intro i _
  rw [evenAt,e _ (samples i),e _ (sphere_neg (samples i))]
  rfl

variable {G P : Finset Wire} {S : Set Wire}

theorem missing (h : History S G P) (o : Outputs S) (hp : P.card ≤ 9) :
    ∃ i, ¬Has P i := by
  by_contra! all
  unfold Has at all
  choose u hu c hc e using all
  let T := P.erase (u 0)
  have size : T.card < 9 := by
    dsimp only [T]
    rw [card_erase_of_mem (hu 0)]
    omega
  obtain ⟨x,nx,hx⟩ := exists_perp (fun w : T => score w.val) (by simpa)
  have other (i : Fin 4) (hi : i ≠ 0) : pairing (score (sq i)) x = 0 := by
    have ne : u i ≠ u 0 := by
      intro he
      have he' := congrFun he (axis i)
      rw [e,e] at he'
      simp [sq,axis,hi,hc i] at he'
    have hy := hx ⟨u i,mem_erase.mpr ⟨ne,hu i⟩⟩
    change pairing (score (u i)) x = 0 at hy
    rw [e,score_smul,pairing_smul_left] at hy
    exact (mul_eq_zero.mp hy).resolve_left (hc i)
  have zero : pairing (score (sq 0)) x = 0 := by
    have hy := congrArg (fun z => pairing z x) sq_sum
    simpa [pairing_add_left,other 1 (by decide),other 2 (by decide),other 3 (by decide)] using hy
  apply nx
  apply span h o
  intro v hv
  by_cases ne : v = u 0
  · rw [ne,e,score_smul,pairing_smul_left,zero,mul_zero]
  exact hx ⟨v,mem_erase.mpr ⟨ne,hv⟩⟩

end QuaternionComplexity.Rot
