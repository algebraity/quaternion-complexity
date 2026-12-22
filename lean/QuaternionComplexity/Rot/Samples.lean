import QuaternionComplexity.Rot.Trace
import QuaternionComplexity.Hamilton.Algebra

/-! Twelve rational unit quaternions suffice to separate all nine
outputs from linear functions and constants. Their rotation matrices
are the signed permutation matrices of the tetrahedral group. -/
namespace QuaternionComplexity.Rot
open Finset

def sample : Fin 12 → V :=
  ![axis 0,axis 1,axis 2,axis 3,
    ![1/2,1/2,1/2,1/2], ![1/2,1/2,1/2,-1/2],
    ![1/2,1/2,-1/2,1/2], ![1/2,1/2,-1/2,-1/2],
    ![1/2,-1/2,1/2,1/2], ![1/2,-1/2,1/2,-1/2],
    ![1/2,-1/2,-1/2,1/2], ![1/2,-1/2,-1/2,-1/2]]

instance (x : V) : Decidable (sphere x) := by unfold sphere;infer_instance

theorem samples : ∀ i, sphere (sample i) := by decide +kernel

theorem sphere_neg {x : V} (h : sphere x) : sphere (-x) := by
  simpa [sphere,pairing] using h

theorem even_rot (x : V) : rotation (-x) = rotation x := by
  funext i;fin_cases i <;> simp [rotation]

def evenAt (w : Wire) (x : V) : ℚ := (w x + w (-x))/2

def score (f : Wire) (j : Fin 9) : ℚ :=
  ∑ i, rotation (sample i) j * evenAt f (sample i)

theorem total_zero : ∀ j : Fin 9, ∑ i, rotation (sample i) j = 0 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem orthogonal : ∀ j k : Fin 9, ∑ i, rotation (sample i) j * rotation (sample i) k =
    4 * (axis k j : ℚ) := by decide +kernel

variable {G P : Finset Wire} {S : Set Wire} {f : Wire} {j : Fin 9}

theorem score_const (c : ℚ) : score (fun _ => c) = 0 := by
  funext i
  have e (x : V) : evenAt (fun _ => c) x = c := by unfold evenAt;ring
  simp [score,e,← sum_mul,total_zero]

theorem score_source (h : source f) : score f = 0 := by
  rcases h with ⟨i,rfl⟩|rfl
  · funext j;simp [score,evenAt]
  exact score_const 1

theorem score_add (a b : ℚ) (u v : Wire) :
    score (a • u + b • v) = a • score u + b • score v := by
  funext i
  simp only [score,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp only [evenAt,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem score_target (h : Target f j) :
    ∃ b : ℚ, b ≠ 0 ∧ score f = b • axis j := by
  obtain ⟨a,ha,hf⟩ := h
  have e (i) : evenAt f (sample i) = a * rotation (sample i) j := by
    rw [evenAt,hf _ (samples i),hf _ (sphere_neg (samples i)),even_rot]
    ring
  refine ⟨a*4,mul_ne_zero ha (by decide),?_⟩
  funext k
  simp only [score,e,Pi.smul_apply,smul_eq_mul]
  rw [mul_assoc,← orthogonal,mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

theorem Target.unique {k : Fin 9} (h : Target f j) (h' : Target f k) : j = k := by
  obtain ⟨a,ha,e⟩ := score_target h
  obtain ⟨b,_,d⟩ := score_target h'
  by_contra ne
  have hh := congrFun (e.symm.trans d) j
  simp [axis,Ne.symm ne,ha] at hh

theorem span (h : History S G P) (out : Outputs S)
    (x : Vec 9 ℚ) (hz : ∀ u ∈ P, pairing (score u) x = 0) : x = 0 := by
  have all := h.induct (fun u => pairing (score u) x = 0)
    (by intro u hu;rw [score_source hu,zero_pairing])
    (by
      intro a b u v _ _ _ hu hv
      rw [score_add,pairing_add_left,pairing_smul_left,pairing_smul_left,hu,hv]
      simp)
    (fun _ _ _ _ _ _ he _ _ => hz _ he)
  funext i
  obtain ⟨u,hu,ht⟩ := out i
  obtain ⟨a,ha,he⟩ := score_target ht
  have e := all u hu
  rw [he,pairing_smul_left,axis_pairing] at e
  exact (mul_eq_zero.mp e).resolve_left ha

theorem products (h : History S G P) (out : Outputs S) : 9 ≤ P.card := by
  simpa using rank_of_pairings (fun u : P => score u.val)
    (fun x hx => span h out x (fun u hu => hx ⟨u,hu⟩))

end QuaternionComplexity.Rot
