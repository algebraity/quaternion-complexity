import QuaternionComplexity.Cross.Plane
import QuaternionComplexity.Front
import QuaternionComplexity.Witness.Cross5
import QuaternionComplexity.Witness.Cross6
import QuaternionComplexity.Witness.Comm5
import QuaternionComplexity.Witness.Comm6

namespace QuaternionComplexity
variable {n p g l r q : ℕ} {F : Type*} [Field F]

namespace Cross

theorem bounds (d : Directions ℚ n)
    (left : 2 ≤ n → Separate d.a → n ≤ 3 + l)
    (right : 2 ≤ n → Separate d.b → n ≤ 3 + r)
    (out : 2 ≤ n → Separate d.c → n ≤ 3 + q)
    (hn : n ≤ p) (hg : n + l + r + q ≤ g + 3) :
    (5 ≤ p ∧ 8 ≤ g) ∨ (6 ≤ p ∧ 3 ≤ g) := by
  have h := rank d
  by_cases h₅ : n ≤ 5
  · have h₂ : 2 ≤ n := by omega
    have := left h₂ (unique d h₅)
    have := right h₂ (unique (d.cycle cycle) h₅)
    have := out h₂ (unique ((d.cycle cycle).cycle cycle) h₅)
    omega
  omega

theorem im_count {a : Fin n → Vec 4 ℚ} (h : Supply a l) (h₂ : 2 ≤ n)
    (hsep : Separate (fun i => im (a i))) : n ≤ 3 + l := by
  apply h.project_count im (fun _ _ => rfl) _ h₂ hsep
  intro i
  cases i using Fin.cases with
  | zero => left; funext j; simp [basis,im,(Fin.succ_pos j).ne]
  | succ i => right; exact ⟨i,by funext j; simp [basis,im]⟩

theorem pairing_pure (x : Vec 4 F) (y : Vec 3 F) :
    pairing x (pureQ y) = pairing (im x) y := by
  simp [pairing,Fin.sum_univ_succ,im,pureQ]

theorem comm_eq (x y : Vec 3 F) (k : Fin 3) :
    commutator (pureQ x) (pureQ y) k = 2 * cross x y k := by
  rw [commutator,commutator_eq]
  fin_cases k <;> simp [im,pureQ,cross]

/-- Restrict to pure inputs and divide the output by two. -/
def ofComm [NeZero (2 : F)] (d : Formula (commutator (F := F)) n) : Directions F n where
  a i := im (d.a i)
  b i := im (d.b i)
  c i := (1/2 : F) • d.c i
  eval x y k := by
    have h := d.eval (pureQ x) (pureQ y) k
    simp only [pairing_pure,comm_eq] at h
    calc
      _ = (1/2 : F) * ∑ i, pairing (im (d.a i)) x * pairing (im (d.b i)) y * d.c i k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by rw [Pi.smul_apply,smul_eq_mul]; ring)
      _ = _ := by rw [h, ← mul_assoc, one_div, inv_mul_cancel₀ (NeZero.ne _), one_mul]

end Cross

variable [CharZero F]

theorem cross_bounds (h : BilinearAt (cross (F := F)) p g) :
    (5 ≤ p ∧ 8 ≤ g) ∨ (6 ≤ p ∧ 3 ≤ g) := by
  obtain ⟨l,r,o,c,hg,hc⟩ := h
  have hr : ∀ x y : Vec 3 ℚ, c.run x y = cross x y := by
    apply c.descend hc
    intro x y k
    fin_cases k <;> simp [cross]
  obtain ⟨n,q,d,_,s,hn,hq⟩ := c.prune hr
  apply Cross.bounds d s.left.count s.right.count s.output.count hn
  unfold Circuit.gates at hg
  omega

theorem commutator_bounds (h : BilinearAt (commutator (F := F)) p g) :
    (5 ≤ p ∧ 8 ≤ g) ∨ (6 ≤ p ∧ 3 ≤ g) := by
  obtain ⟨l,r,o,c,hg,hc⟩ := h
  have hr : ∀ x y : Vec 4 ℚ, c.run x y = commutator x y := by
    apply c.descend hc
    intro x y k
    fin_cases k <;> simp [commutator,im,hamilton]
  obtain ⟨n,q,d,_,s,hn,hq⟩ := c.prune hr
  have half : Scale (1/2) := .weight .half
  apply Cross.bounds (Cross.ofComm d) (Cross.im_count s.left) (Cross.im_count s.right)
    (s.output.scale half).count hn
  unfold Circuit.gates at hg
  omega

theorem cross_front (F : Type*) [Field F] [CharZero F] :
    IsFront (BilinearAt (cross (F := F))) [(5,8),(6,3)] :=
  front_pair (Witness.cross5_attains F) (Witness.cross6_attains F)
    (by decide) (by decide) (fun _ _ => cross_bounds)

theorem commutator_front (F : Type*) [Field F] [CharZero F] :
    IsFront (BilinearAt (commutator (F := F))) [(5,8),(6,3)] :=
  front_pair (Witness.comm5_attains F) (Witness.comm6_attains F)
    (by decide) (by decide) (fun _ _ => commutator_bounds)

end QuaternionComplexity
