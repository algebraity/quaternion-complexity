import QuaternionComplexity.Residue.Pairs

/-! Two patterns forced by a three-gate mode. In the first pattern
two triangles have one term in common. In the second, four pairs of
terms give a tight slice for each of the six edges. -/
namespace QuaternionComplexity.R3
open Imag

def Wing (s : Scope) (z : Spot) (x y : W) :=
  ∃ p a b, Good s [x,y] ⟨z,p⟩ ∧ Good s [x,x-y] a ∧ Good s [y,y-x] b ∧
    Cross x ⟨z,p⟩ a ∧ Cross y ⟨z,p⟩ b ∧ Cross (x-y) a b

def Twin (x y u v : W) :=
  ∃ s z, Low s ∧ Wing s z x y ∧ Wing s z u v

def Star (x y u : W) :=
  ∃ s d a b c, Mid s ∧ Good s [x,y,u] d ∧
    Good s [x,x-y,x-u] a ∧ Good s [y,y-x,y-u] b ∧ Good s [u,u-x,u-y] c ∧
    Cross x d a ∧ Cross y d b ∧ Cross u d c ∧
    Cross (x-y) a b ∧ Cross (x-u) a c ∧ Cross (y-u) b c

def wing (x y : W) (z : ℕ) (l : List ℕ) (k : List ℕ → Bool) :=
  every (fun p =>
    pick [x,x-y] (clear x (z,p)) (fun a =>
      let m := push a (push (z,p) l)
      !partialFits m || pick [y,y-x] (clear y (z,p) &&& clear (x-y) a) (fun b =>
        let t := push b m
        !partialFits t || k t))) 256 (diag [x,y] &&& off [x,y] z)

def twinAt (x y u v : W) (z : ℕ) :=
  wing x y z [] fun l => wing u v z l fun w => !fitsLow w

def twin (x y u v : W) :=
  every (twinAt x y u v) 256 (diag [x,y,u,v])

def starAt (x y u : W) (d : PairId) :=
  pick [x,x-y,x-u] (clear x d) fun a =>
    let m := push a (push d [])
    !fitsMid m || pick [y,y-x,y-u] (clear y d &&& clear (x-y) a) fun b =>
      let t := push b m
      !fitsMid t ||
        pick [u,u-x,u-y] (clear u d &&& clear (x-u) a &&& clear (y-u) b) fun c =>
          !fitsMid (push c t)

def star (x y u : W) := pick [x,y,u] full (starAt x y u)

end QuaternionComplexity.R3
