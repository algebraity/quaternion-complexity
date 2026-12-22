import QuaternionComplexity.Hamilton.Doubles

/-! Each node that appears fewer than four times must be incident to
a gate. For ten terms, seven nodes leave no room for parallel nodes. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset

variable {n g : ℕ} {d : Decomp n} {z u v w : V}

structure Link (z u v : V) : Prop where
  tip : ∀ x, pairing u x = 0 → pairing v x = 0 → pairing z x = 0
  fst : ∀ x, pairing z x = 0 → pairing v x = 0 → pairing u x = 0
  snd : ∀ x, pairing z x = 0 → pairing u x = 0 → pairing v x = 0

theorem Mix.link (h : Mix u v w) : Link w u v :=
  ⟨fun _ => h.pair,fun _ => h.left,fun _ => h.swap.left⟩

theorem Link.swap (h : Link z u v) : Link z v u :=
  ⟨fun x a b => h.tip x b a,h.snd,h.fst⟩

theorem Link.flip (h : Link z u v) : Link u z v :=
  ⟨h.fst,h.tip,fun x a b => h.snd x b a⟩

namespace Bank
variable (B : Bank d g)

theorem touches (hz : z ∈ B.nodes) (small : B.occ z < 4) :
    ∃ u ∈ B.nodes, ∃ v ∈ B.nodes, ∃ w ∈ B.nodes, Mix u v w ∧ u ≠ w ∧ v ≠ w ∧
      (z = u ∨ z = v ∨ z = w) := by
  by_contra hn
  have avoid {u v w} (hu : u ∈ B.nodes) (hv : v ∈ B.nodes) (hw : w ∈ B.nodes)
      (h : Mix u v w) (h₁ : u ≠ w) (h₂ : v ≠ w) : ¬(z = u ∨ z = v ∨ z = w) :=
    fun he => hn ⟨u,hu,v,hv,w,hw,h,h₁,h₂,he⟩
  have axis_z : ∃ i, z = basis i := by
    by_contra! ne
    apply B.closed (fun w => w ≠ z) (fun i => (ne i).symm) _ z hz rfl
    intro u hu v hv w hw h eu ev ew
    subst w
    exact avoid hu hv hw h eu ev (.inr (.inr rfl))
  obtain ⟨i,rfl⟩ := axis_z
  have perp : ∀ v ∈ B.nodes, v = basis i ∨ pairing v (axis i) = 0 := by
    apply B.closed
    · intro j
      by_cases he : j = i
      · exact .inl (by rw [he])
      exact .inr (by simp [basis,he])
    intro u hu v hv w hw h eu ev
    by_cases h₁ : u = w
    · rwa [← h₁]
    by_cases h₂ : v = w
    · rwa [← h₂]
    have he := avoid hu hv hw h h₁ h₂
    exact .inr (h.pair (eu.resolve_left (fun e => he (.inl e.symm)))
      (ev.resolve_left (fun e => he (.inr (.inl e.symm)))))
  have b := B.slice (axis i) (by intro h; have := congrFun h i; simp [axis] at this)
    (B.nodes.erase (basis i)) (fun v hv => (perp v (mem_erase.mp hv).2).resolve_left
      (mem_erase.mp hv).1)
  have e := add_sum_erase B.nodes B.occ hz
  rw [B.total B.subset] at e
  omega

theorem shrink (hu : u ∈ B.nodes) (hne : v ≠ u) (he : ∃ c : ℚ, v = c • u) :
    ∃ C : Bank d g, C.used ⊆ B.nodes.erase v := by
  let f : Fin n → V := fun i => if B.wire i = v then u else B.wire i
  have hmem (i) : f i ∈ B.nodes.erase v := by
    unfold f
    split
    · exact mem_erase.mpr ⟨hne.symm,hu⟩
    next h => exact mem_erase.mpr ⟨h,B.mem _⟩
  have hh (i) : ∃ c : ℚ, d.a i = c • f i := by
    obtain ⟨a,ha⟩ := B.repr i
    unfold f
    split
    next h =>
      obtain ⟨b,hb⟩ := he
      exact ⟨a*b,by rw [ha,h,hb,mul_smul]⟩
    exact ⟨a,ha⟩
  refine ⟨{B with wire := f, mem := fun i => mem_of_mem_erase (hmem i), repr := hh},?_⟩
  intro w hw
  obtain ⟨i,_,rfl⟩ := mem_image.mp hw
  exact hmem i

theorem ten_all (hn : n = 10) (hg : g ≤ 3) : B.used = B.nodes ∧ B.nodes.card = 7 := by
  have := B.ten_used hn
  have := B.card
  have := card_le_card B.subset
  exact ⟨eq_of_subset_of_card_le B.subset (by omega),by omega⟩

theorem ten_diff (hn : n = 10) (hg : g ≤ 3) (hu : u ∈ B.nodes) (hw : w ∈ B.nodes)
    (hne : u ≠ w) (hm : Mix u v w) : u ≠ v := by
  intro e
  subst v
  obtain ⟨a,b,_,_,hs⟩ := hm.eqn
  obtain ⟨C,hC⟩ := B.shrink hu hne.symm ⟨a+b,by rw [add_smul,hs]⟩
  have h := (C.ten_used hn).trans (card_le_card hC)
  rw [card_erase_of_mem hw,(B.ten_all hn hg).2] at h
  omega

theorem linked (hn : n = 10) (hg : g ≤ 3) (h : B.occ z = 2) :
    ∃ u v, u ≠ v ∧ B.occ u = 1 ∧ B.occ v = 1 ∧ Link z u v := by
  obtain ⟨he,_⟩ := B.ten_all hn hg
  have pos (v) (hv : v ∈ B.nodes) := (B.pos _).mpr (he.symm ▸ hv : v ∈ B.used)
  obtain ⟨a,ha,b,hb,c,hc,hm,ac,bc,heq⟩ :=
    B.touches (B.subset ((B.pos _).mp (by omega : 0 < B.occ z))) (by omega)
  have ab := B.ten_diff hn hg ha hc ac hm
  have := B.triple ab ac bc hm
  have := pos a ha
  have := pos b hb
  have := pos c hc
  rcases heq with rfl|rfl|rfl
  · exact ⟨_,_,bc,by omega,by omega,hm.link.flip.swap⟩
  · exact ⟨_,_,ac,by omega,by omega,hm.swap.link.flip.swap⟩
  exact ⟨_,_,ab,by omega,by omega,hm.link⟩

end Bank
end QuaternionComplexity.H
