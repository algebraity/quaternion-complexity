import QuaternionComplexity.Rot.Samples
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! For each output there are two perpendicular pairs in the unit
sphere where its values are +1 and −1, respectively. The same value is
taken on a rational combination of the two points. Three such evaluations
force the even part of any affine product to equal its constant term. -/
namespace QuaternionComplexity.Rot

def arc (x y : V) := (3/5 : ℚ) • x + (4/5 : ℚ) • y

def level (j : Fin 9) (k : ℚ) (p : Fin 12 × Fin 12) :=
  rotation (sample p.1) j = k ∧ rotation (sample p.2) j = k ∧
    sphere (arc (sample p.1) (sample p.2)) ∧
    rotation (arc (sample p.1) (sample p.2)) j = k

instance (j : Fin 9) (k : ℚ) (p : Fin 12 × Fin 12) : Decidable (level j k p) := by
  unfold level;infer_instance

def pos : Fin 9 → Fin 12 × Fin 12 :=
  ![(0,1),(5,11),(4,9),(4,10),(0,2),(8,11),(6,11),(4,7),(0,3)]

def neg : Fin 9 → Fin 12 × Fin 12 :=
  ![(2,3),(6,8),(7,10),(7,9),(1,3),(5,6),(5,8),(9,10),(1,2)]

set_option maxHeartbeats 4000000 in
theorem levels : ∀ j, level j 1 (pos j) ∧ level j (-1) (neg j) := by decide +kernel

theorem constant_on_arc (a b c d t : ℚ)
    (h : a*c = t) (k : b*d = t) (e : (3/5*a+4/5*b) * (3/5*c+4/5*d) = t) : t = 0 := by
  have eq : a*d+b*c = 0 := by linear_combination 25/12 * e - 3/4 * h - 4/3 * k
  have s : (a*d)^2 + t^2 = 0 := by
    linear_combination a*d * eq - b*d * h - t * k
  nlinarith [sq_nonneg (a*d)]

theorem pairing_neg (u x : V) : pairing u (-x) = -pairing u x :=
  (innerLin u).map_neg _

theorem even_affine {f : Wire} {a : ℚ} {u : V} (h : ∀ x, f x = a + pairing u x) (x : V) :
    evenAt f x = a := by
  rw [evenAt,h,h,pairing_neg]
  ring

theorem even_mul {f g : Wire} {a b : ℚ} {u v : V} (h : ∀ x, f x = a + pairing u x)
    (k : ∀ x, g x = b + pairing v x) (x : V) :
    evenAt (f*g) x = a*b + pairing u x * pairing v x := by
  simp only [evenAt,Pi.mul_apply,h,k,pairing_neg]
  ring

variable {f g : Wire} {j : Fin 9}

theorem Target.even {a : ℚ} (h : ∀ x, sphere x → f x = a * rotation x j)
    (x : V) (hx : sphere x) : evenAt f x = a * rotation x j := by
  rw [evenAt,h x hx,h _ (sphere_neg hx),even_rot]
  ring

theorem Target.no_mul (t : Target (f*g) j) (hf : IsAffineForm f) (hg : IsAffineForm g) :
    False := by
  obtain ⟨a,u,hu⟩ := hf
  obtain ⟨b,v,hv⟩ := hg
  obtain ⟨s,hs,he⟩ := t
  have at_point (k) (x : V) (hx : sphere x) (h : rotation x j = k) :
      pairing u x * pairing v x = s*k-a*b := by
    have e := Target.even he x hx
    rw [even_mul hu hv,h] at e
    exact eq_sub_of_add_eq' e
  have test {k p} (l : level j k p) : s*k-a*b = 0 := by
    have e := at_point _ _ l.2.2.1 l.2.2.2
    simp only [arc,pairing_add_right,pairing_smul_right] at e
    exact constant_on_arc _ _ _ _ _ (at_point _ _ (samples _) l.1)
      (at_point _ _ (samples _) l.2.1) e
  have a := test (levels j).1
  have b := test (levels j).2
  apply hs
  linear_combination (a-b)/2

theorem Target.no_affine (h : Target f j) (hf : IsAffineForm f) : False :=
  (show Target (f * (1 : Wire)) j by rwa [mul_one]).no_mul hf
    ⟨1,0,fun x => by simp⟩

end QuaternionComplexity.Rot
