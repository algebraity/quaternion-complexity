import QuaternionComplexity.Imag.Assemble

/-! The tests with zero target are symmetric and traceless. Represent
their five free coordinates by a balanced ternary label. -/
namespace QuaternionComplexity.Imag
open Finset

def symmetric (x : Vec 5 K) : Probe :=
  ![x 0,x 2,x 3,x 2,x 1,x 4,x 3,x 4,-x 0-x 1]

def slot : Fin 5 → Fin 9 := ![0,4,1,2,5]

def row (r : ℕ) := symmetric (pt 5 r)

def pivot (r : ℕ) : Fin 5 :=
  if r ≤ 1 then 0 else if r ≤ 4 then 1 else if r ≤ 13 then 2 else if r ≤ 40 then 3 else 4

def skips (r : ℕ) (i : Fin 5) : Bool := ((r+121) / 3^i.val % 3) == 1

theorem row_pivot {r} (hr : r ∈ List.range' 1 121) : row r (slot (pivot r)) ≠ 0 := by
  have h : ∀ r : Fin 121, row (r.val+1) (slot (pivot (r.val+1))) ≠ 0 := by decide +kernel
  rw [List.mem_range'] at hr
  cases r with
  | zero => omega
  | succ r => exact h ⟨r,by omega⟩

theorem row_skip {r} (hr : r ∈ List.range' 1 121) (i) :
    skips r i = true ↔ row r (slot i) = 0 := by
  have h : ∀ r : Fin 121, ∀ i, skips (r.val+1) i = true ↔ row (r.val+1) (slot i) = 0 := by
    decide +kernel
  rw [List.mem_range'] at hr
  cases r with
  | zero => omega
  | succ r => exact h ⟨r,by omega⟩ i

theorem zero_target (w : Probe) (h : target w = 0) :
    w = symmetric (fun i => w (slot i)) := by
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  have h₂ := congrFun h 2
  have h₃ := congrFun h 3
  simp [target,sub_eq_zero] at h₀ h₁ h₂ h₃
  funext i
  fin_cases i <;> simp [symmetric,slot,h₀,h₁,h₂,h₃]

theorem row_rep {w : Probe} (hw : w ≠ 0) (h : target w = 0) :
    ∃ r ∈ List.range' 1 121, w = row r ∨ w = -row r := by
  let x : Vec 5 K := fun i => w (slot i)
  have he : w = symmetric x := zero_target _ h
  have ne : x ≠ 0 := by
    intro e
    rw [e] at he
    exact hw (he.trans (by decide))
  have rep : ∀ v : Vec 5 K, v ≠ 0 →
      (1 ≤ label v ∧ label v < 122) ∧ (v = pt 5 (label v) ∨ v = -pt 5 (label v)) := by
    decide +kernel
  obtain ⟨h₁,h₂⟩ := rep x ne
  refine ⟨label x,List.mem_range'.mpr ⟨label x-1,by omega,by omega⟩,?_⟩
  rw [he]
  rcases h₂ with e|e
  · exact .inl (congrArg symmetric e)
  right
  refine (congrArg symmetric e).trans ?_
  unfold row
  generalize label x = k
  funext i;fin_cases i <;> simp [symmetric]; ring

def rowNo (r : ℕ) := balanced (row r)

theorem row_no {r} (hr : r ∈ List.range' 1 121) : decode (rowNo r) = row r := by
  have h : ∀ a : Fin 121, decode (rowNo (a.val+1)) = row (a.val+1) := by decide +kernel
  rw [List.mem_range'] at hr
  cases r with
  | zero => omega
  | succ r => exact h ⟨r,by omega⟩

end QuaternionComplexity.Imag
