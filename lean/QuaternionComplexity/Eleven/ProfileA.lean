import QuaternionComplexity.Eleven.Singular

/-! With another three-gate mode, the only possible multiplicities
along the chain are 2, 2, 2, 2, 1, 1, 1. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset

def ProfileA (w : Label → ℕ) : Prop := ∀ i, w i = if i.val < 4 then 2 else 1

namespace Frame
variable {n : ℕ} {d : Decomp n} (A : Frame d.a) {s t : Fin n}

theorem scalar (ne : s ≠ t) (h : A.atTags {6} = {s,t}) (i : Fin 4)
    (hi : (A.other i).card = 2) :
    ScalarSlice (A.amp s • d.c s) (A.amp t • d.c t) (d.b s) (d.b t) (A.dual (axis i)) := by
  have hs : A.tag s = 6 := by
    have : s ∈ A.atTags {6} := by rw [h]; simp
    simpa using this
  have ht : A.tag t = 6 := by
    have : t ∈ A.atTags {6} := by rw [h]; simp
    simpa using this
  have miss {u} (hu : A.tag u = 6) : u ∉ A.other i := by
    simp only [other,mem_tags,hu]
    fin_cases i <;> decide
  let W := insert s (insert t (A.other i))
  have hw : Tight d (A.dual (axis i)) W := by
    refine ⟨A.dual_ne _,?_,?_⟩
    · unfold W
      rw [card_insert_of_notMem (by simp [ne,miss hs]),
        card_insert_of_notMem (miss ht),hi]
    intro k hk
    simp [W] at hk
    exact A.outside h i k hk.2.2 hk.1 hk.2.1
  rw [← A.center hs i,← A.center ht i]
  exact hw.scalar (by simp [W]) (by simp [W]) ne

theorem no_two_centers (hc : A.freq 6 = 2) (small : ∀ i, (A.other i).card ≤ 3)
    (i j : Fin 4) (ne : i ≠ j) (hi : (A.other i).card = 2) (hj : (A.other j).card = 2) :
    False := by
  obtain ⟨s,t,hst,h⟩ := card_eq_two.mp
    (show (A.atTags {6}).card = 2 by rw [A.count,sum_singleton,hc])
  have p := A.scalar hst h i hi
  have q := A.scalar hst h j hj
  have hs : A.tag s = 6 := by
    have : s ∈ A.atTags {6} := by rw [h]; simp
    simpa using this
  have ht : A.tag t = 6 := by
    have : t ∈ A.atTags {6} := by rw [h]; simp
    simpa using this
  have hz : K (d.b t) (A.amp s • d.c s) = 0 := by
    apply A.dual_perp
    intro k
    obtain ⟨y,hy,he⟩ := residual d hst (small k) (A.outside h k)
    rw [A.center hs k,A.center ht k] at he
    exact p.singular q (A.dual_indep ne) (a := 1) hy (by rwa [one_smul])
  exact p.indep.1.left (cancel p.indep.2.right hz)

theorem profile (hn : n = 11) (h : Supply d.b 3) : ProfileA A.freq := by
  obtain ⟨ha,hb,hc,hf,hm⟩ := A.paired hn h
  have small (i : Fin 4) : (A.other i).card ≤ 3 := by
    rw [A.other_size]
    fin_cases i <;> norm_num [leaf,elbow] <;> omega
  rcases hm with ⟨hp,hq,hz⟩|⟨hp,hq,hz⟩|⟨hp,hq,hz⟩
  · intro i
    fin_cases i <;> norm_num [ha,hb,hc,hf,hp,hq,hz]
  · exact (A.no_two_centers hz small 2 3 (by decide)
      (by rw [A.other_size]; norm_num [leaf,elbow,hc,hq])
      (by rw [A.other_size]; norm_num [leaf,elbow,hf,hq])).elim
  exact (A.no_two_centers hz small 0 1 (by decide)
    (by rw [A.other_size]; norm_num [leaf,elbow,ha,hp])
    (by rw [A.other_size]; norm_num [leaf,elbow,hb,hp])).elim

end Frame
end QuaternionComplexity.H
