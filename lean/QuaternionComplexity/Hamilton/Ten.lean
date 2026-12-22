import QuaternionComplexity.Hamilton.Incidence

/-! A three-gate supply at ten terms would have three doubled nodes.
Each of those needs two single neighbours. The plane and hyperplane
caps prohibit sharing any single neighbour, but only four are available. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset

variable {n g : ℕ} {d : Decomp n}

namespace Bank

variable (B : Bank d g)
theorem no_sharing (hn : n = 10) {z z' u v w : V} (ne : z ≠ z')
    (hz : B.occ z = 2) (hz' : B.occ z' = 2) (hu : B.occ u = 1) (hv : B.occ v = 1)
    (hw : B.occ w = 1) (huv : u ≠ v) (huw : u ≠ w) (a : Link z u v) (b : Link z' u w) :
    False := by
  have diff {x y} (hx : B.occ x = 2) (hy : B.occ y = 1) : x ≠ y := by
    intro e
    rw [e] at hx
    omega
  by_cases he : v = w
  · subst w
    have h := B.cap ![u,v] {z,z',u} (by
      simp
      exact ⟨fun x hx => a.tip x (hx 0) (hx 1),fun x hx => b.tip x (hx 0) (hx 1),Inside.elem _ 0⟩)
    simp [ne,diff hz hu,diff hz' hu,hz,hz',hu,required,hn] at h
  have h := B.cap ![z,z',u] {z,z',u,v,w} (by
    simp
    exact ⟨Inside.elem _ 0,Inside.elem _ 1,Inside.elem _ 2,
      fun x hx => a.snd x (hx 0) (hx 2),fun x hx => b.snd x (hx 1) (hx 2)⟩)
  simp [ne,diff hz hu,diff hz hv,diff hz hw,diff hz' hu,diff hz' hv,diff hz' hw,huv,huw,
    he,hz,hz',hu,hv,hw,required,hn] at h

include B in
theorem ten (hn : n = 10) : 4 ≤ g := by
  by_contra! hg
  obtain ⟨he,hc⟩ := B.ten_all hn (by omega)
  have hu : B.used.card = 7 := he ▸ hc
  have hd : B.doubles.card = 3 := by
    have := B.ten_mass hn hu.le
    omega
  have occ z (hz : z ∈ B.doubles) : B.occ z = 2 := (mem_filter.mp hz).2
  choose u v ne ho hp lk using fun z hz => B.linked hn (by omega) (occ z hz)
  let f (z : B.doubles) : Finset V := {u z.val z.property, v z.val z.property}
  have pairs (z : B.doubles) (x) (hx : x ∈ f z) :
      ∃ y, x ≠ y ∧ B.occ x = 1 ∧ B.occ y = 1 ∧ Link z.val x y := by
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨_,ne _ _,ho _ _,hp _ _,lk _ _⟩
    rw [mem_singleton.mp hx]
    exact ⟨_,(ne _ _).symm,hp _ _,ho _ _,(lk _ _).swap⟩
  have disj : (↑(univ : Finset ↥B.doubles) : Set ↥B.doubles).PairwiseDisjoint f := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨a,ha,hx,oa,la⟩ := pairs i _ hxi
    obtain ⟨b,hb,_,ob,lb⟩ := pairs j _ hxj
    exact B.no_sharing hn (fun h => hij (Subtype.ext h)) (occ _ i.property) (occ _ j.property)
      hx oa ob ha hb la lb
  have sub : univ.biUnion f ⊆ B.used \ B.doubles := by
    intro x hx
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp hx
    obtain ⟨_,_,hx,_⟩ := pairs z x hz
    exact mem_sdiff.mpr ⟨(B.pos x).mp (by omega),fun h => by have := occ _ h; omega⟩
  have le := card_le_card sub
  have sub' : B.doubles ⊆ B.used := filter_subset _ _
  have h₂ (z : B.doubles) : (f z).card = 2 := card_pair (ne _ _)
  rw [card_biUnion disj,card_sdiff_of_subset sub'] at le
  simp [h₂,hd,hu] at le

end Bank

theorem ten_gates (h : Supply d.a g) (hn : n = 10) : 4 ≤ g := by
  obtain ⟨B⟩ := bank h
  exact B.ten hn

end QuaternionComplexity.H
