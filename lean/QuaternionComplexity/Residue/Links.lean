import QuaternionComplexity.Residue.Sources
import QuaternionComplexity.Residue.Reduce

/-! An edge joins two disjoint pairs of terms. The two ends
can use opposite orientations of the slice. A fixed coefficient is
attached to each term for the entire pattern. -/
noncomputable section
namespace QuaternionComplexity.R3
open Imag Finset

abbrev Keys := Finset Tag
abbrev Count := Tag → ℕ
abbrev Weighting := Tag → ℚ
abbrev IndexPair (n : ℕ) := Fin n × Fin n

variable {n : ℕ} {d : H.Decomp n} {s : Scope} {A : H.Frame d.a} {α : Weighting}
  {w : Count} {I J : Keys} {p q : IndexPair n} {X Y : H.V} {x y : W}

structure Group (A : H.Frame d.a) (I : Keys) (p : IndexPair n) : Prop where
  ne : p.1 ≠ p.2
  eqn : A.atTags I = {p.1,p.2}

theorem group (hw : A.freq = w) (I : Keys) (h : ∑ j ∈ I, w j = 2) :
    ∃ p, Group A I p := by
  obtain ⟨i,j,ne,e⟩ := card_eq_two.mp (show (A.atTags I).card = 2 by rw [A.count,hw,h])
  exact ⟨(i,j),ne,e⟩

theorem Group.left (g : Group A I p) : p.1 ∈ A.atTags I := by rw [g.eqn];simp
theorem Group.right (g : Group A I p) : p.2 ∈ A.atTags I := by rw [g.eqn];simp
theorem Group.card (g : Group A I p) : (A.atTags I).card = 2 := by rw [g.eqn,card_pair g.ne]

def Test (w : Count) (I J : Keys) (X : H.V) :=
  X ≠ 0 ∧ ∀ j : Tag, w j ≠ 0 → j ∉ I → j ∉ J → H.values X j = 0

def Edge (w : Count) (α : Weighting) (I J : Keys) (X Y : H.V) :=
  Disjoint I J ∧ Test w I J X ∧ Test w I J Y ∧
  (∀ i ∈ I, H.values X i = α i) ∧ (∀ j ∈ J, H.values Y j = α j)

instance : Decidable (Test w I J X) := by unfold Test;infer_instance
instance : Decidable (Edge w α I J X Y) := by unfold Edge;infer_instance

theorem edge_tight (hw : A.freq = w) (p₁ : Group A I p) (q₁ : Group A J q)
    (dis : Disjoint I J) (t : Test w I J X) :
    H.Tight d (A.dual X) (A.atTags I ∪ A.atTags J) := by
  constructor
  · intro e
    exact t.1 (by rw [← A.coords_dual X,e,map_zero])
  · have h : Disjoint (A.atTags I) (A.atTags J) :=
      disjoint_left.mpr fun i hi hj => disjoint_left.mp dis (A.mem_tags.mp hi) (A.mem_tags.mp hj)
    rw [card_union_of_disjoint h,p₁.card,q₁.card]
  intro i hi
  have nz : w (A.tag i) ≠ 0 := by
    rw [← hw]
    exact card_ne_zero.mpr ⟨i,by simp⟩
  simp only [mem_union,A.mem_tags,not_or] at hi
  rw [A.eval,A.coords_dual,t.2 _ nz hi.1 hi.2,mul_zero]

structure Marking (A : H.Frame d.a) (s : Scope) (α : Weighting) where
  e : Bundle d s
  z : Fin n → K
  coeff : ∀ i, Mod3 (A.amp i * α (A.tag i)) (z i)

theorem marking (A : H.Frame d.a) (e : Bundle d s) {u : Fin 4 → W}
    (r : ∀ i, Reduce (A.dual (axis i)) (u i)) (hα : ∀ j, α j = 1 ∨ α j = -1) :
    Nonempty (Marking A s α) := by
  have step (i) : ∃ z, Mod3 (A.amp i * α (A.tag i)) z := by
    obtain ⟨j,hj⟩ := (show ∀ t : Tag, ∃ j : Fin 4, H.values (axis j) t = 1 by decide +kernel) (A.tag i)
    have h := reduce_pair (e.left i) (r j)
    rw [A.eval,A.coords_dual,hj,mul_one] at h
    rcases hα (A.tag i) with he|he
    · rw [he];exact ⟨_,h.mul Mod3.one⟩
    rw [he];exact ⟨_,h.mul Mod3.one.neg⟩
  choose z hz using step
  exact ⟨⟨e,z,hz⟩⟩

structure Link (s : Scope) (x y : W) (p q : Duo) : Prop where
  left : Good s [x] p
  right : Good s [y] q
  cross : Cross x p q

namespace Marking
variable (m : Marking A s α)

def point (i) := m.e.spot i (m.z i)
def pair (p : IndexPair n) : Duo := ⟨m.point p.1,m.point p.2⟩

theorem face {S} (h : H.Tight d (A.dual X) S) (r : Reduce (A.dual X) x)
    (g : Group A I p) (sub : A.atTags I ⊆ S) (he : ∀ i ∈ I, H.values X i = α i) :
    Good s [x] (m.pair p) := by
  have showOn (i) (hi : i ∈ A.atTags I) : On x (m.point i) := by
    apply m.e.on h r (sub hi)
    rw [A.eval,A.coords_dual,he _ (A.mem_tags.mp hi)]
    exact m.coeff i
  refine ⟨m.e.holds _ _,m.e.holds _ _,?_,?_,?_⟩
  · rw [Along,List.forall_mem_singleton];exact showOn _ g.left
  · rw [Along,List.forall_mem_singleton];exact showOn _ g.right
  rw [Separate,List.forall_mem_singleton]
  exact m.e.apart h r (sub g.left) (sub g.right) g.ne (m.z _) (m.z _)

theorem link (hw : A.freq = w) (gp : Group A I p) (gq : Group A J q)
    (rx : Reduce (A.dual X) x) (ry : Reduce (A.dual Y) y) (t : Edge w α I J X Y) :
    Link s x y (m.pair p) (m.pair q) := by
  obtain ⟨dis,tx,ty,hx,hy⟩ := t
  have a := edge_tight hw gp gq dis tx
  have b := edge_tight hw gp gq dis ty
  have cross {i j} (hi : i ∈ A.atTags I) (hj : j ∈ A.atTags J) :
      Apart x (m.point i) (m.point j) := by
    refine m.e.apart a rx (mem_union_left _ hi) (mem_union_right _ hj) ?_ _ _
    rintro rfl
    exact disjoint_left.mp dis (A.mem_tags.mp hi) (A.mem_tags.mp hj)
  exact ⟨m.face a rx gp subset_union_left hx,m.face b ry gq subset_union_right hy,
    cross gp.left gq.left,cross gp.left gq.right,cross gp.right gq.left,cross gp.right gq.right⟩

end Marking
end QuaternionComplexity.R3
