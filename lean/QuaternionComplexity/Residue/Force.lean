import QuaternionComplexity.Residue.Profiles

/-! Use all six tight slices for each of the admissible profiles. The
profile with three central terms uses differences of leaf coordinates.
One leaf then has coefficient -1 throughout the shared pair. -/
noncomputable section
namespace QuaternionComplexity.R3
open Imag Finset

def plus : Weighting := fun _ => 1
def reversed : Weighting := fun i => if i = 0 then -1 else 1

variable {n : ℕ} {d : H.Decomp n} {s : Scope} {A : H.Frame d.a}
  {u : Fin 4 → W} (e : Bundle d s) (r : ∀ i, Reduce (A.dual (axis i)) (u i))
include e r

theorem forceA (hw : A.freq = freqA) (hs : Low s) : Pattern (u 0) (u 1) (u 2) (u 3) := by
  obtain ⟨m⟩ := marking A e r (α := plus) (by decide)
  obtain ⟨i,hi⟩ := group hw {0} (by decide)
  obtain ⟨j,hj⟩ := group hw {1} (by decide)
  obtain ⟨k,hk⟩ := group hw {2} (by decide)
  obtain ⟨l,hl⟩ := group hw {3} (by decide)
  have single (t : Tag) (ht : freqA t = 1) : ∃ p, A.atTags {t} = {p} :=
    card_eq_one.mp (by rw [A.count,hw,sum_singleton,ht])
  obtain ⟨z,hz⟩ := single 6 rfl
  have common (t : Tag) (ht : freqA t = 1) (ne : t ≠ 6) :
      ∃ p, Group A {6,t} (z,p) := by
    obtain ⟨p,hp⟩ := single t ht
    have eq (j : Tag) (v : Fin n) (h : A.atTags {j} = {v}) : A.tag v = j := by
      have g : v ∈ A.atTags {j} := by rw [h];simp
      simpa using g
    refine ⟨p,?_,?_⟩
    · change z ≠ p
      rintro rfl
      exact ne ((eq _ _ hp).symm.trans (eq _ _ hz))
    have un : A.atTags {6,t} = A.atTags {6} ∪ A.atTags {t} := by ext; simp
    rw [un,hz,hp,singleton_union]
  obtain ⟨p,hp⟩ := common 4 rfl (by decide)
  obtain ⟨q,hq⟩ := common 5 rfl (by decide)
  exact .inl ⟨s,m.point z,hs,
    m.wing hw hp hi hj (r 0) (r 1) (by decide +kernel),
    m.wing hw hq hk hl (r 2) (r 3) (by decide +kernel)⟩

theorem force (hw : Cases A.freq) (hs : Mid s) : Pattern (u 0) (u 1) (u 2) (u 3) := by
  obtain ⟨m⟩ := marking A e r (α := plus) (by decide)
  rcases hw with h|h|h|h|h|h
  · exact forceA e r h (.inr (.inr hs))
  · obtain ⟨b⟩ := marking A e r (α := reversed) (by decide +kernel)
    exact .inr (.inl (b.star hs h {0} {1} {2} {3} (by decide) (by decide) (by decide)
      (by decide) (dual_sub (r 1) (r 0)) (dual_sub (r 2) (r 0)) (dual_sub (r 3) (r 0))
      (by decide +kernel)))
  · exact .inr (.inr (.inl (m.star hs h {6} {1,4} {2} {3} (by decide) (by decide)
      (by decide) (by decide) (r 1) (r 2) (r 3) (by decide +kernel))))
  · exact .inr (.inr (.inr (.inl (m.star hs h {6} {0,4} {2} {3} (by decide) (by decide)
      (by decide) (by decide) (r 0) (r 2) (r 3) (by decide +kernel)))))
  · exact .inr (.inr (.inr (.inr (.inl (m.star hs h {6} {3,5} {0} {1} (by decide) (by decide)
      (by decide) (by decide) (r 3) (r 0) (r 1) (by decide +kernel))))))
  exact .inr (.inr (.inr (.inr (.inr (m.star hs h {6} {2,5} {0} {1} (by decide) (by decide)
    (by decide) (by decide) (r 2) (r 0) (r 1) (by decide +kernel))))))

end QuaternionComplexity.R3
