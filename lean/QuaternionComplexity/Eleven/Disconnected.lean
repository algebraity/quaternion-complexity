import QuaternionComplexity.Eleven.Cuts

noncomputable section
namespace QuaternionComplexity.H
open Finset
variable {n g : ℕ} {d : Decomp n} {x u v w p q r s : V} {S : Set V}

abbrev Ray (p : V) := Inside ![p]
abbrev Two (p q : V) := Inside ![p,q]
abbrev Three (p q r : V) := Inside ![p,q,r]

theorem ray (p : V) : Ray p p := Inside.elem _ 0

theorem Ray.in_pair (h : Ray u x) (hv : Two p q u) : Two p q x :=
  fun y hy => h y (fun i => by fin_cases i; exact hv y hy)

theorem Ray.in_three (h : Ray u x) (hv : Three p q r u) : Three p q r x :=
  fun y hy => h y (fun i => by fin_cases i; exact hv y hy)

theorem Two.in_three (h : Two p q x) (r) : Three p q r x :=
  fun y hy => h y (fun i => by fin_cases i; exact hy 0; exact hy 1)

def Split211 (S : Set V) (p q r s : V) :=
  ∀ v ∈ S, Two p q v ∨ Ray r v ∨ Ray s v

def Split1111 (S : Set V) (p q r s : V) :=
  ∀ v ∈ S, Ray p v ∨ Ray q v ∨ Ray r v ∨ Ray s v

theorem Split211.in_pairs (h : Split211 S p q r s) {v} (hv : v ∈ S) :
    Two p q v ∨ Two r s v := by
  rcases h _ hv with h|h|h
  · exact .inl h
  · exact .inr (h.in_pair (Inside.elem _ 0))
  exact .inr (h.in_pair (Inside.elem _ 1))

theorem Split211.in_three (h : Split211 S p q r s) {v} (hv : v ∈ S) :
    Three p q r v ∨ Ray s v := by
  rcases h _ hv with h|h|h
  · exact .inl (h.in_three _)
  · exact .inl (h.in_three (Inside.elem _ 2))
  exact .inr h

theorem Split211.swap (h : Split211 S p q r s) : Split211 S p q s r :=
  fun _ hv => (h _ hv).imp_right Or.symm

namespace Bank
variable (B : Bank d g)

theorem bad211 (hn : n = 11) (hg : g ≤ 3) (h : Split211 S p q r s)
    (e : Extend 1 S B.nodes) : False := by
  obtain ⟨u,hu,v,hv,w,hm,eq⟩ := e.last
  have bad {r s} (hp : Split211 S p q r s) (hw : Three p q r w) : False := by
    apply B.no_split hn hg p q r s
    intro z hz
    change z ∈ (B.nodes : Set V) at hz
    rw [eq] at hz
    rcases Set.mem_insert_iff.mp hz with rfl|hz
    · exact .inl hw
    exact hp.in_three hz
  have either {a b} (ha : Two p q a) (hb : b ∈ S) (hm : Mix a b w) : False := by
    rcases h _ hb with hb|hb|hb
    · exact bad h (Two.in_three (hm.closed ha hb) _)
    · exact bad h (hm.closed (ha.in_three _) (hb.in_three (Inside.elem _ 2)))
    exact bad h.swap (hm.closed (ha.in_three _) (hb.in_three (Inside.elem _ 2)))
  rcases h.in_pairs hu with ha|ha
  · exact either ha hv hm
  rcases h.in_pairs hv with hb|hb
  · exact either hb hu hm.swap
  apply B.no_planes hn p q r s
  intro z hz
  change z ∈ (B.nodes : Set V) at hz
  rw [eq] at hz
  rcases Set.mem_insert_iff.mp hz with rfl|hz
  · exact .inr (hm.closed ha hb)
  exact h.in_pairs hz

theorem bad1111 (hn : n = 11) (hg : g ≤ 3) (h : Split1111 S p q r s)
    (e : Extend 2 S B.nodes) : False := by
  obtain ⟨u,hu,v,hv,w,hm,he⟩ := e.unfold
  have step {p q r s} (hh : Split1111 S p q r s) (hw : Two p q w) : False := by
    refine B.bad211 hn hg (p := p) (q := q) (r := r) (s := s) ?_ he
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl|hz
    · exact .inl hw
    rcases hh _ hz with hz|hz|hz
    · exact .inl (hz.in_pair (Inside.elem _ 0))
    · exact .inl (hz.in_pair (Inside.elem _ 1))
    exact .inr hz
  have one {p q r s} (hh : Split1111 S p q r s) (ha : Ray p u) : False := by
    rcases hh _ hv with hb|hb|hb|hb
    · exact step hh (Ray.in_pair (hm.closed ha hb) (Inside.elem _ 0))
    · exact step hh (hm.closed (ha.in_pair (Inside.elem _ 0)) (hb.in_pair (Inside.elem _ 1)))
    · refine step (p := p) (q := r) (r := q) (s := s) ?_
        (hm.closed (ha.in_pair (Inside.elem _ 0)) (hb.in_pair (Inside.elem _ 1)))
      intro z hz; specialize hh z hz; tauto
    refine step (p := p) (q := s) (r := q) (s := r) ?_
      (hm.closed (ha.in_pair (Inside.elem _ 0)) (hb.in_pair (Inside.elem _ 1)))
    intro z hz; specialize hh z hz; tauto
  rcases h _ hu with ha|ha|ha|ha
  · exact one h ha
  · apply one (q := p) (r := r) (s := s) _ ha
    intro z hz; specialize h z hz; tauto
  · apply one (q := p) (r := q) (s := s) _ ha
    intro z hz; specialize h z hz; tauto
  apply one (q := p) (r := q) (s := r) _ ha
  intro z hz; specialize h z hz; tauto

include B in
theorem min_three (hn : n = 11) : 3 ≤ g := by
  by_contra! hg
  have h : Split1111 (Set.range basis) (basis 0) (basis 1) (basis 2) (basis 3) := by
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact .inl (ray _)
    · exact .inr (.inl (ray _))
    · exact .inr (.inr (.inl (ray _)))
    exact .inr (.inr (.inr (ray _)))
  have inc : Extend 2 (Set.range basis) B.nodes := by
    have pad {k} (e : Extend k (Set.range basis) B.nodes) :
        Extend (k+1) (Set.range basis) B.nodes := by
      let z : V := basis 0
      have hm : z ∈ Set.range basis := ⟨0,rfl⟩
      have half : Scale (1/2) := .weight .half
      exact .gate hm hm (w := z) ⟨1/2,1/2,half,half,by rw [← add_smul]; norm_num⟩
        (by rwa [Set.insert_eq_of_mem hm])
    have e := B.extension
    match g with
    | 0 => exact pad (pad e)
    | 1 => exact pad e
    | 2 => exact e
    | k+3 => omega
  exact B.bad1111 hn (by omega) h inc

end Bank
end QuaternionComplexity.H
