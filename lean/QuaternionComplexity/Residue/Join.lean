import QuaternionComplexity.Residue.Links

/-! Assemble the simultaneous constraints from single tight slices. -/
noncomputable section
namespace QuaternionComplexity.R3
open Imag

variable {n : ℕ} {d : H.Decomp n} {s : Scope} {A : H.Frame d.a} {α : Weighting}
  {w : Count} {I J L M : Keys} {p q r : IndexPair n} {X Y Z : H.V} {x y u : W}

theorem dual_sub (rx : Reduce (A.dual X) x) (ry : Reduce (A.dual Y) y) :
    Reduce (A.dual (X-Y)) (x-y) := by
  rw [H.Frame.dual,map_sub]
  exact reduce_sub rx ry

theorem Good.cons {l : List W} {a : Duo} (h : Good s [x] a) (k : Good s l a) :
    Good s (x::l) a := by
  refine ⟨h.a,h.b,?_,?_,?_⟩
  · rw [Along,List.forall_mem_cons]
    exact ⟨h.left x (by simp),k.left⟩
  · rw [Along,List.forall_mem_cons]
    exact ⟨h.right x (by simp),k.right⟩
  rw [Separate,List.forall_mem_cons]
  exact ⟨h.sep x (by simp),k.sep⟩

def Triangle (w : Count) (α : Weighting) (I J L : Keys) (X Y : H.V) :=
  Edge w α I J X X ∧ Edge w α I L Y Y ∧ Edge w α J L (X-Y) (Y-X)

instance : Decidable (Triangle w α I J L X Y) := by unfold Triangle;infer_instance

theorem Marking.wing (m : Marking A s α) (hw : A.freq = w) (gp : Group A I p)
    (gq : Group A J q) (gr : Group A L r) (rx : Reduce (A.dual X) x)
    (ry : Reduce (A.dual Y) y) (t : Triangle w α I J L X Y) : Wing s (m.point p.1) x y := by
  have a := m.link hw gp gq rx rx t.1
  have b := m.link hw gp gr ry ry t.2.1
  have c := m.link hw gq gr (dual_sub rx ry) (dual_sub ry rx) t.2.2
  exact ⟨m.point p.2,m.pair q,m.pair r,a.left.cons b.left,a.right.cons c.left,
    b.right.cons c.right,a.cross,b.cross,c.cross⟩

def Tetra (w : Count) (α : Weighting) (I J L M : Keys) (X Y Z : H.V) :=
  Triangle w α I J L X Y ∧ Edge w α I M Z Z ∧
  Edge w α J M (X-Z) (Z-X) ∧ Edge w α L M (Y-Z) (Z-Y)

instance : Decidable (Tetra w α I J L M X Y Z) := by unfold Tetra;infer_instance

theorem Marking.star (m : Marking A s α) (hs : Mid s) (hw : A.freq = w)
    (I J L M : Keys) (gi : ∑ j ∈ I, w j = 2) (gj : ∑ j ∈ J, w j = 2)
    (gl : ∑ j ∈ L, w j = 2) (gm : ∑ j ∈ M, w j = 2)
    (rx : Reduce (A.dual X) x) (ry : Reduce (A.dual Y) y) (rz : Reduce (A.dual Z) u)
    (t : Tetra w α I J L M X Y Z) : Star x y u := by
  obtain ⟨i,hi⟩ := group hw I gi
  obtain ⟨j,hj⟩ := group hw J gj
  obtain ⟨l,hl⟩ := group hw L gl
  obtain ⟨k,hk⟩ := group hw M gm
  obtain ⟨⟨ab,ac,bc⟩,ad,bd,cd⟩ := t
  have a := m.link hw hi hj rx rx ab
  have b := m.link hw hi hl ry ry ac
  have c := m.link hw hi hk rz rz ad
  have f := m.link hw hj hl (dual_sub rx ry) (dual_sub ry rx) bc
  have g := m.link hw hj hk (dual_sub rx rz) (dual_sub rz rx) bd
  have h := m.link hw hl hk (dual_sub ry rz) (dual_sub rz ry) cd
  exact ⟨s,m.pair i,m.pair j,m.pair l,m.pair k,hs,
    a.left.cons (b.left.cons c.left),a.right.cons (f.left.cons g.left),
    b.right.cons (f.right.cons h.left),c.right.cons (g.right.cons h.right),
    a.cross,b.cross,c.cross,f.cross,g.cross,h.cross⟩

end QuaternionComplexity.R3
