import QuaternionComplexity.Count
import QuaternionComplexity.Norm

/-! Use the cyclic form of quaternion multiplication. The map K is the
conjugate of the product. Undoing it in either input needs no division.
These identities also let us prove the pencil estimates over ℚ. -/
namespace QuaternionComplexity
noncomputable section
open Finset

variable {D I g n : ℕ}

theorem pairing_add_left (x y z : Vec D ℚ) :
    pairing (x+y) z = pairing x z + pairing y z := by
  simp [pairing,add_mul,sum_add_distrib]

theorem pairing_add_right (x y z : Vec D ℚ) :
    pairing x (y+z) = pairing x y + pairing x z := (innerLin x).map_add _ _

theorem pairing_sub_left (x y z : Vec D ℚ) :
    pairing (x-y) z = pairing x z - pairing y z := by
  simp [pairing,sub_mul,sum_sub_distrib]

theorem pairing_sub_right (x y z : Vec D ℚ) :
    pairing x (y-z) = pairing x y - pairing x z := (innerLin x).map_sub _ _

theorem pairing_self_ne {x : Vec D ℚ} (hx : x ≠ 0) : pairing x x ≠ 0 :=
  fun h => hx (pairing_self_zero x h)

/-- The adjoint in coordinates. -/
def pull (A : Vec I ℚ →ₗ[ℚ] Vec D ℚ) (x : Vec D ℚ) : Vec I ℚ :=
  fun i => pairing x (A (axis i))

theorem axis_sum (x : Vec I ℚ) : ∑ i, x i • (axis i : Vec I ℚ) = x := by
  funext j
  simp [Finset.sum_apply,axis,mul_ite]

@[simp] theorem pull_apply (A : Vec I ℚ →ₗ[ℚ] Vec D ℚ) (x y) :
    pairing (pull A x) y = pairing x (A y) := by
  have e := congrArg (fun z => innerLin x (A z)) (axis_sum y)
  simp only [map_sum,map_smul,innerLin_apply,smul_eq_mul] at e
  rw [← e]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

theorem Ready.transport {S : Set (Vec I ℚ)} {T : Set (Vec D ℚ)} {x}
    (h : Ready S x) (A : Vec I ℚ →ₗ[ℚ] Vec D ℚ)
    (ha : ∀ y ∈ S, Ready T (A y)) : Ready T (A x) := by
  obtain ⟨a,h,z,hz,rfl⟩ := h
  rw [map_smul]
  exact (ha z hz).scale h

theorem Pool.transport {S : Set (Vec I ℚ)} (h : Pool g S)
    (A : Vec I ℚ →ₗ[ℚ] Vec D ℚ) (ha : ∀ i, Ready (Set.range basis) (A (basis i))) :
    ∃ T, Pool g T ∧ ∀ y ∈ S, Ready T (A y) := by
  induction h with
  | start =>
    refine ⟨_,.start,?_⟩
    rintro _ ⟨i,rfl⟩
    exact ha i
  | @gate g S u v _ hu hv ih =>
    obtain ⟨T,ht,hs⟩ := ih
    refine ⟨_,ht.gate (hu.transport A hs) (hv.transport A hs),?_⟩
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl|hy
    · rw [map_add]
      exact .of_mem (Set.mem_insert _ _)
    exact (hs _ hy).mono (Set.subset_insert _ _)

theorem Supply.transport {a : Fin n → Vec I ℚ} (h : Supply a g)
    (A : Vec I ℚ →ₗ[ℚ] Vec D ℚ) (ha : ∀ i, Ready (Set.range basis) (A (basis i))) :
    Supply (fun i => A (a i)) g := by
  obtain ⟨S,hS,hs⟩ := h
  obtain ⟨T,hT,ht⟩ := hS.transport A ha
  exact ⟨T,hT,fun i => (hs i).transport A ht⟩

namespace H

abbrev V := Vec 4 ℚ
def bar : V →ₗ[ℚ] V where
  toFun := conjQ
  map_add' x y := by funext i; fin_cases i <;> simp [conjQ,add_comm]
  map_smul' a x := by funext i; fin_cases i <;> simp [conjQ]

@[simp] theorem bar_bar (x : V) : bar (bar x) = x := by
  funext i; fin_cases i <;> simp [bar,conjQ]

theorem bar_pair (x y : V) : pairing (bar x) (bar y) = pairing x y := by
  simp [pairing,bar,conjQ,Fin.sum_univ_succ]

theorem bar_axis (i : Fin 4) : Ready (Set.range basis) (bar (basis i)) := by
  refine ⟨if i = 0 then 1 else -1,?_,basis i,⟨i,rfl⟩,?_⟩
  · split
    · exact Scale.one
    exact .weight .neg
  funext j
  fin_cases i <;> fin_cases j <;> norm_num [basis,bar,conjQ]

def K (x y : V) := bar (hamilton x y)

theorem cyclic (x y z : V) : pairing (K x y) z = pairing (K y z) x := by
  simp [K,bar,conjQ,hamilton,pairing,Fin.sum_univ_succ]
  ring

theorem reverse (x y : V) : K (bar x) (bar y) = bar (K y x) := by
  funext i
  fin_cases i <;> simp [K,bar,conjQ,hamilton] <;> ring

theorem undo (x y : V) : K (K x y) x = pairing x x • y := by
  funext i
  fin_cases i <;> simp [K,bar,conjQ,hamilton,pairing,Fin.sum_univ_succ] <;> ring

theorem undo' (x y : V) : K y (K x y) = pairing y y • x := by
  funext i
  fin_cases i <;> simp [K,bar,conjQ,hamilton,pairing,Fin.sum_univ_succ] <;> ring

theorem K_add (x y z : V) : K x (y+z) = K x y + K x z := by
  funext i; fin_cases i <;> simp [K,bar,conjQ,hamilton] <;> ring

theorem add_K (x y z : V) : K (x+y) z = K x z + K y z := by
  funext i; fin_cases i <;> simp [K,bar,conjQ,hamilton] <;> ring

@[simp] theorem K_smul (c : ℚ) (x y : V) : K x (c • y) = c • K x y := by
  funext i; fin_cases i <;> simp [K,bar,conjQ,hamilton] <;> ring

@[simp] theorem smul_K (c : ℚ) (x y : V) : K (c • x) y = c • K x y := by
  funext i; fin_cases i <;> simp [K,bar,conjQ,hamilton] <;> ring

def left (x : V) : V →ₗ[ℚ] V where
  toFun := K x
  map_add' := K_add x
  map_smul' c y := K_smul c x y

def right (y : V) : V →ₗ[ℚ] V where
  toFun x := K x y
  map_add' x x' := add_K x x' y
  map_smul' c x := smul_K c x y

@[simp] theorem zero_K (x : V) : K 0 x = 0 := (right x).map_zero
@[simp] theorem K_zero (x : V) : K x 0 = 0 := (left x).map_zero

theorem cancel {x y : V} (hx : x ≠ 0) (h : K x y = 0) : y = 0 := by
  have e := undo x y
  rw [h,zero_K] at e
  exact (smul_eq_zero.mp e.symm).resolve_left (pairing_self_ne hx)

theorem cancel' {x y : V} (hy : y ≠ 0) (h : K x y = 0) : x = 0 := by
  have e := undo' x y
  rw [h,K_zero] at e
  exact (smul_eq_zero.mp e.symm).resolve_left (pairing_self_ne hy)

end H
end
end QuaternionComplexity
