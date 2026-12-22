import QuaternionComplexity.Hamilton.Algebra

/-! Cyclic rotation permutes the stage budgets. Reversing two arguments
costs conjugations, which are free coordinate sign changes. -/
namespace QuaternionComplexity.H
noncomputable section
open Finset

variable {n l r q p g : ℕ}

abbrev Decomp (n : ℕ) := Formula K n

theorem bar_adj (x y : V) : pairing (bar x) y = pairing x (bar y) := by
  simpa using bar_pair x (bar y)

def ofHamilton (d : Formula (hamilton (F := ℚ)) n) : Decomp n where
  a := d.a
  b := d.b
  c i := bar (d.c i)
  eval x y k := by
    have e := d.tri x y (bar (axis k))
    simp only [← bar_adj,pairing_axis] at e
    exact e

theorem ofHamilton_stages {d : Formula (hamilton (F := ℚ)) n}
    (s : Stages d l r q) : Stages (ofHamilton d) l r q :=
  ⟨s.left,s.right,s.output.transport bar bar_axis⟩

def rev (d : Decomp n) : Decomp n where
  a i := bar (d.b i)
  b i := bar (d.a i)
  c i := bar (d.c i)
  eval x y k := by
    have e := d.tri (bar y) (bar x) (bar (axis k))
    rw [reverse,bar_pair,pairing_axis] at e
    simp only [← bar_adj,pairing_axis] at e
    rw [← e]
    exact sum_congr rfl (fun _ _ => by rw [mul_comm (pairing _ x)])

theorem rev_stages {d : Decomp n} (s : Stages d l r q) : Stages (rev d) r l q :=
  ⟨s.right.transport bar bar_axis,s.left.transport bar bar_axis,s.output.transport bar bar_axis⟩

abbrev cyc (d : Decomp n) : Decomp n := d.cycle cyclic

theorem cyc_stages {d : Decomp n} (s : Stages d l r q) : Stages (cyc d) r q l :=
  ⟨s.right,s.output,s.left⟩

theorem sorted (d : Decomp n) (s : Stages d l r q) :
    ∃ i j k, i ≤ j ∧ j ≤ k ∧ i+j+k = l+r+q ∧ ∃ d' : Decomp n, Stages d' i j k := by
  have s₁ := cyc_stages s
  have s₂ := cyc_stages s₁
  rcases le_total l r with h|h
  · rcases le_total r q with e|e
    · exact ⟨l,r,q,h,e,rfl,_,s⟩
    rcases le_total l q with f|f
    · exact ⟨l,q,r,f,e,by omega,_,rev_stages s₂⟩
    exact ⟨q,l,r,f,h,by omega,_,s₂⟩
  rcases le_total l q with e|e
  · exact ⟨r,l,q,h,e,by omega,_,rev_stages s⟩
  rcases le_total r q with f|f
  · exact ⟨r,q,l,f,e,by omega,_,s₁⟩
  exact ⟨q,r,l,f,h,by omega,_,rev_stages s₁⟩

theorem budget {F : Type*} [Field F] [CharZero F]
    (h : BilinearAt (hamilton (F := F)) p g) :
    ∃ n l r q, l ≤ r ∧ r ≤ q ∧ n ≤ p ∧ n + l + r + q ≤ g + 4 ∧
      ∃ d : Decomp n, Stages d l r q := by
  obtain ⟨n,l,r,q,d,_,s,hn,hg⟩ := hamilton_budget h
  obtain ⟨i,j,k,h₁,h₂,e,hd⟩ := sorted _ (ofHamilton_stages s)
  exact ⟨n,i,j,k,h₁,h₂,hn,by omega,hd⟩

theorem live_budget {F : Type*} [Field F] [CharZero F]
    (c : Circuit 4 4 4 l r p q) (hl : c.live)
    (h : ∀ x y : Vec 4 F, c.run x y = hamilton x y) :
    ∃ i j k, i ≤ j ∧ j ≤ k ∧ p+i+j+k ≤ c.gates+4 ∧
      ∃ d : Decomp p, Stages d i j k := by
  obtain ⟨o,s,hg⟩ := c.separated hl (c.hamilton_rat h)
  obtain ⟨i,j,k,h₁,h₂,e,hd⟩ := sorted _ (ofHamilton_stages s)
  exact ⟨i,j,k,h₁,h₂,by unfold Circuit.gates; omega,hd⟩

end
end QuaternionComplexity.H
