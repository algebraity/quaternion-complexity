import QuaternionComplexity.Decomposition

/-! Substitute linear wires into a linear stage. The new width is
computed along with a map sending old wire numbers to the new ones. -/
namespace QuaternionComplexity
variable {F : Type*} [Field F] {n m p k a b d l r o : ℕ}

structure Rewired (p m : ℕ) where
  width : ℕ
  stage : Stage p width
  index : Fin m → Fin width

def Stage.after (t : Stage p k) (f : Fin n → Fin k) :
    {m : ℕ} → Stage n m → Rewired p m
  | _, .axes => ⟨k,t,f⟩
  | _, .gate s a i b j =>
    let v := Stage.after t f s
    ⟨v.width + 1,v.stage.gate a (v.index i) b (v.index j),
      Fin.cons 0 (fun i => (v.index i).succ)⟩

theorem Stage.after_width (s : Stage n m) (t : Stage p k) (f : Fin n → Fin k) :
    (Stage.after t f s).width + n = m + k := by
  induction s with
  | axes => simp [after,add_comm]
  | gate _ _ _ _ _ ih => simp only [after]; omega

theorem Stage.after_eval (s : Stage n m) (t : Stage p k) (f : Fin n → Fin k)
    (x : Vec p F) (i : Fin m) :
    (Stage.after t f s).stage.run x ((Stage.after t f s).index i) = s.run (fun j => t.run x (f j)) i := by
  induction s with
  | axes => rfl
  | gate _ _ _ _ _ ih =>
    cases i using Fin.cases with
    | zero => simp only [after,run,Fin.cons_zero,ih]
    | succ i => exact ih i

def Rewired.rewidth (s : Rewired p m) (h : s.width = k) : Stage p k :=
  h ▸ s.stage

theorem Rewired.eval (s : Rewired p m) (h : s.width = k) (x : Vec p F) (i : Fin m) :
    (s.rewidth h).run x (Fin.cast h (s.index i)) = s.stage.run x (s.index i) := by
  subst k
  rfl

namespace Circuit

def repair (i : Fin p) : Stage (p+1) (p+2) := Stage.axes.gate .twice i.succ .neg 0

def ref (i j : Fin p) : Fin (p+2) := if j = i then 0 else j.succ.succ

def merge (i : Fin p) (x : Vec (p+1) F) : Vec p F :=
  fun j => if j = i then 2*x i.succ - x 0 else x j.succ

theorem repair_eq (i : Fin p) (x : Vec (p+1) F) :
    (fun j => (repair i).run x (ref i j)) = merge i x := by
  funext j
  by_cases e : j = i
  · simp [e,repair,ref,Stage.run,merge,Weight.act,sub_eq_add_neg]
  simp [repair,ref,e,Stage.run,merge]

variable (c : Circuit a b d l r p o) (i : Fin p)

def patch := Stage.after (repair i) (ref i) c.output

theorem patch_width : (c.patch i).width = p+1+(o+1) := by
  have h := c.output.after_width (repair i) (ref i)
  unfold patch
  omega

def duplicate : Circuit a b d l r (p+1) (o+1) where
  left := c.left
  right := c.right
  products := Fin.cons (c.products i) c.products
  output := (c.patch i).rewidth (c.patch_width i)
  ports k := ((c.ports k).1, Fin.cast (c.patch_width i) ((c.patch i).index (c.ports k).2))

theorem duplicate_expand (x : Vec (p+1) F) :
    (c.duplicate i).expand x = c.expand (merge i x) := by
  funext j
  have h := (c.patch i).eval (c.patch_width i) x (c.ports j).2
  unfold patch at h
  rw [Stage.after_eval,repair_eq] at h
  simp only [expand,duplicate,patch,h]

theorem duplicate_run (x : Vec a F) (y : Vec b F) :
    (c.duplicate i).run x y = c.run x y := by
  rw [run,run,duplicate_expand]
  congr 1
  funext j
  by_cases e : j = i
  · simp [merge,duplicate,e]
    ring
  simp [merge,e,duplicate]

theorem expand_scale (c : Circuit a b d l r p o) (x : Vec p F) (u : F) :
    c.expand (u • x) = u • c.expand x := by
  funext j
  rw [c.expand_linear,Pi.smul_apply,c.expand_linear]
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

theorem duplicate_live (h : c.live) : (c.duplicate i).live := by
  have hit (k : Fin (p+1)) (j : Fin p) (u : ℚ) (hu : u ≠ 0)
      (e : merge i (axis k) = u • (axis j : Vec p ℚ)) :
      ∃ r, (c.duplicate i).expand (axis k : Vec (p+1) ℚ) r ≠ 0 := by
    obtain ⟨r,hr⟩ := h j
    exact ⟨r,by rw [duplicate_expand,e,c.expand_scale,Pi.smul_apply,smul_eq_mul]
                exact mul_ne_zero hu hr⟩
  intro k
  cases k using Fin.cases with
  | zero =>
    apply hit _ i (-1) (by norm_num)
    funext j
    by_cases he : j = i
    · simp [he,merge,axis,(Fin.succ_pos i).ne]
    simp [he,merge,axis,Ne.symm he,(Fin.succ_pos j).ne]
  | succ k =>
    by_cases he : k = i
    · subst k
      apply hit _ i 2 (by norm_num)
      funext j
      by_cases he : j = i
      · simp [merge,axis,he]
      simp [merge,axis,he,Ne.symm he]
    apply hit _ k 1 one_ne_zero
    funext j
    by_cases hj : j = i <;> simp [merge,axis,hj,he]

end Circuit
end QuaternionComplexity
