import QuaternionComplexity.Eleven.ProfileA
import QuaternionComplexity.Hamilton.ThreeTerms

/-! In a profile-A stage the two sets of six terms overlap in the
centre. On either set any two terms occur together on a tight slice. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset

variable {n : ℕ} {d : Decomp n} {a : Fin n → V}

structure Sides (a : Fin n → V) extends Frame a where
  profile : ProfileA toFrame.freq
  center : Fin n
  unique : toFrame.atTags {6} = {center}

theorem sides (hn : n = 11) (h : Supply d.a 3) (k : Supply d.b 3) : Nonempty (Sides d.a) := by
  obtain ⟨A⟩ := frame (d := d) h hn
  have ha := A.profile hn k
  have h₁ : (A.atTags {6}).card = 1 := by rw [A.count,sum_singleton,ha]; decide
  obtain ⟨i,hi⟩ := card_eq_one.mp h₁
  exact ⟨⟨A,ha,i,hi⟩⟩

def ends (b : Bool) : Finset Label := if b then {2,3,5,6} else {0,1,4,6}
def singles : Finset Label := {4,5,6}
def leaves : Finset Label := {0,1,2,3}

namespace Sides
variable (A : Sides a)

theorem freq_eq (i) : A.freq i = if i.val < 4 then 2 else 1 := A.profile i

def side (b : Bool) := A.atTags (ends b)

@[simp] theorem mem_side (b) (i) : i ∈ A.side b ↔ A.tag i ∈ ends b := A.mem_tags

theorem size (b : Bool) : (A.side b).card = 6 := by
  rw [side,A.count]
  cases b <;> norm_num [ends,A.freq_eq]

theorem center_iff (i) : A.tag i = 6 ↔ i = A.center := by
  simpa only [A.unique,mem_singleton] using (A.mem_tags (L := {6}) (i := i)).symm

@[simp] theorem center_tag : A.tag A.center = 6 := (A.center_iff _).mpr rfl

@[simp] theorem center_mem (b) : A.center ∈ A.side b := by
  rw [mem_side,center_tag]; cases b <;> decide

theorem both {b i} (hi : i ∈ A.side b) (hj : i ∈ A.side (!b)) : i = A.center := by
  apply (A.center_iff _).mp
  rw [mem_side] at hi hj
  have h : ∀ b x, x ∈ ends b → x ∈ ends (!b) → x = 6 := by decide
  exact h b _ hi hj

theorem union (b) : A.side b ∪ A.side (!b) = univ := by
  ext i
  simp only [mem_union,mem_side,mem_univ,iff_true]
  exact (show ∀ b x, x ∈ ends b ∨ x ∈ ends (!b) by decide) b _

theorem on_side (i) : ∃ b, i ∈ A.side b := by
  have : i ∈ A.side false ∪ A.side (!false) := by rw [A.union]; simp
  rcases mem_union.mp this with h|h
  · exact ⟨_,h⟩
  exact ⟨_,h⟩

theorem broad (b) : Broad a (A.side b) := by
  cases b
  · apply Broad.of_two (A.f 2) (A.f 3)
    intro i hi
    rw [A.eqn i]
    apply Inside.scale
    rw [mem_side] at hi
    generalize A.tag i = j at *
    fin_cases j <;> norm_num [ends] at hi
    · exact Inside.elem _ 0
    · exact Inside.elem _ 1
    exact (Inside.elem _ 0).add (Inside.elem _ 1)
  apply Broad.of_two (A.f 0) (A.f 1)
  intro i hi
  rw [A.eqn i]
  apply Inside.scale
  rw [mem_side] at hi
  generalize A.tag i = j at *
  fin_cases j <;> norm_num [ends] at hi
  · exact Inside.elem _ 0
  · exact Inside.elem _ 1
  exact (Inside.elem _ 0).add (Inside.elem _ 1)

def masks (b : Bool) : Fin 3 → Finset Label :=
  if b then ![{2,3},{2,5,6},{3,5,6}] else ![{0,1},{0,4,6},{1,4,6}]

def probes (b : Bool) : Fin 3 → V :=
  if b then ![![0,0,1,-1],axis 2,axis 3] else ![![1,-1,0,0],axis 0,axis 1]

theorem probes_ne (b i) : probes b i ≠ 0 := by
  intro he
  have e := congrFun he 0
  have f := congrFun he 1
  have g := congrFun he 2
  have h := congrFun he 3
  cases b <;> fin_cases i <;> norm_num [probes,axis] at *

theorem probes_off (b i j) (hj : j ∉ masks b i) : values (probes b i) j = 0 := by
  cases b <;> fin_cases i <;> fin_cases j <;> norm_num [values,masks,probes,axis] at *

theorem mask_cover : ∀ b i j, i ∈ ends b → j ∈ ends b →
    ∃ k, i ∈ masks b k ∧ j ∈ masks b k := by decide

theorem tight (A : Sides d.a) (b k) : Tight d (A.dual (probes b k)) (A.atTags (masks b k)) := by
  constructor
  · intro hz
    have e := A.coords_dual (probes b k)
    rw [hz,map_zero] at e
    exact probes_ne _ _ e.symm
  · rw [A.count]
    cases b <;> fin_cases k <;> norm_num [masks,A.freq_eq]
  intro i hi
  rw [A.eval,A.coords_dual,probes_off _ _ _ (fun h => hi (A.mem_tags.mpr h)),mul_zero]

theorem coactive (A : Sides d.a) {b i j} (hi : i ∈ A.side b) (hj : j ∈ A.side b) :
    ∃ x W, Tight d x W ∧ i ∈ W ∧ j ∈ W := by
  obtain ⟨k,u,v⟩ := mask_cover b _ _ ((A.mem_side _ _).mp hi) ((A.mem_side _ _).mp hj)
  exact ⟨_,_,A.tight b k,A.mem_tags.mpr u,A.mem_tags.mpr v⟩

end Sides
end QuaternionComplexity.H
