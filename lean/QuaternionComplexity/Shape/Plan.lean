import QuaternionComplexity.Residue.Reduce
import QuaternionComplexity.Hamilton.Ten
import Mathlib.Data.Fin.Tuple.Sort

/-! A vertex for each source and each instruction, even when two wires
take the same value. A gate contributes an unordered set of its ports.
The list of sets retains multiplicity. -/
namespace QuaternionComplexity.Shape
open Imag Finset

abbrev Mask (N : ℕ) := Finset (Fin N)
abbrev Graph (N : ℕ) := List (Mask N)
abbrev Weights (N : ℕ) := Fin N → ℕ
abbrev Labels (n : ℕ) := Fin n → ℕ

variable {N n m : ℕ} {a : Labels n} {w : Weights N} {G G₂ : Graph N}

def hits (G : Graph N) (S : Mask N) := G.countP (fun e => decide (e ⊆ S))
def mass (w : Weights N) (S : Mask N) := ∑ i ∈ S, w i
def weight (t : Fin n → Fin N) (j : Fin N) := #{i | t i = j}

def Allowed (n : ℕ) (w : Weights N) (G : Graph N) :=
  ∀ S, mass w S + H.required (S.card - hits G S) ≤ n

def Gate (f : Fin N → W) (e : Mask N) :=
  ∃ i j k, e = {i,j,k} ∧ i ≠ k ∧ j ≠ k ∧
    ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ f k = a • f i + b • f j

def Reaches (s : Fin 4 → Fin N) (G : Graph N) :=
  ∀ S : Mask N, (∀ i, s i ∈ S) → (∀ e ∈ G, (e \ S).card ≠ 1) → ∀ i, i ∈ S

structure Plan (a : Labels n) (w : Weights N) (G : Graph N) where
  f : Fin N → W
  t : Fin n → Fin N
  s : Fin 4 → Fin N
  axes : ∀ i, f (s i) = axis i
  use : ∀ i, a i = label (f (t i))
  counts : w = weight t
  bounds : Allowed n w G
  gates : ∀ e ∈ G, Gate f e
  reach : Reaches s G

theorem Gate.size {f : Fin N → W} {e} (h : Gate f e) : e.card = 2 ∨ e.card = 3 := by
  obtain ⟨i,j,k,rfl,ik,jk,_⟩ := h
  by_cases ij : i = j
  · subst i;simp [jk]
  simp [ik,jk,ij]

theorem mass_eq (t : Fin n → Fin N) (S : Mask N) :
    mass (weight t) S = #{i | t i ∈ S} := sum_card_fiberwise_eq_card_filter univ S t

theorem mass_univ (t : Fin n → Fin N) : mass (weight t) univ = n := by
  rw [mass_eq];simp

theorem mono_required {j k : ℕ} (h : j ≤ k) : H.required k ≤ H.required j := by
  by_cases e : k ≤ 3
  · have t : j ≤ 3 := by omega
    interval_cases k <;> interval_cases j <;> decide
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ k by omega)
  rw [Nat.add_comm]
  exact Nat.zero_le _

theorem Allowed.take {L} (h : Allowed n w (G ++ L)) : Allowed n w G := by
  intro S
  apply le_trans _ (h S)
  apply Nat.add_le_add_left
  apply mono_required
  simp only [hits,List.countP_append]
  omega

def rename (π : Equiv.Perm (Fin N)) (G : Graph N) : Graph N :=
  G.map (Finset.map π.toEmbedding)

theorem move_hits (π : Equiv.Perm (Fin N)) (G : Graph N) (S : Mask N) :
    hits (rename π G) (S.map π.toEmbedding) = hits G S := by
  simp only [hits,rename,List.countP_map,Function.comp_def,map_subset_map]

theorem Gate.map {f : Fin N → W} {e} (h : Gate f e) (π : Equiv.Perm (Fin N)) :
    Gate (f ∘ π.symm) (e.map π.toEmbedding) := by
  obtain ⟨i,j,k,rfl,ik,jk,c,d,hc,hd,he⟩ := h
  exact ⟨π i,π j,π k,by simp,π.injective.ne ik,π.injective.ne jk,c,d,hc,hd,by simpa⟩

theorem Reaches.map {s} (h : Reaches s G) (π : Equiv.Perm (Fin N)) :
    Reaches (π ∘ s) (rename π G) := by
  intro S hS hG i
  let U := S.map π.symm.toEmbedding
  have hu : U.map π.toEmbedding = S := by ext; simp [U]
  rw [← hu]
  refine mem_map.mpr ⟨π.symm i,h U ?_ ?_ _,by simp⟩
  · intro j
    exact mem_map.mpr ⟨π (s j),hS j,by simp⟩
  intro e he
  have hh := hG (e.map π.toEmbedding) (List.mem_map_of_mem he)
  rwa [← hu,← map_sdiff,card_map] at hh

theorem Plan.move (p : Plan a w G) (π : Equiv.Perm (Fin N)) {v : Weights N}
    (hw : ∀ i, v (π i) = w i) : Nonempty (Plan a v (rename π G)) := by
  refine ⟨⟨p.f ∘ π.symm,π ∘ p.t,π ∘ p.s,by simp [p.axes],by simp [← p.use],
    ?_,?_,?_,p.reach.map π⟩⟩
  · funext i
    obtain ⟨j,rfl⟩ := π.surjective i
    simp [hw,p.counts,weight]
  · intro S
    let U := S.map π.symm.toEmbedding
    have hu : U.map π.toEmbedding = S := by ext; simp [U]
    rw [← hu,move_hits,card_map,mass,sum_map]
    simp only [Equiv.toEmbedding_apply,hw]
    exact p.bounds U
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact (p.gates f hf).map π

theorem Plan.perm (p : Plan a w G) (e : G.Perm G₂) : Nonempty (Plan a w G₂) := by
  refine ⟨⟨p.f,p.t,p.s,p.axes,p.use,p.counts,?_,fun f hf => p.gates f (e.mem_iff.mpr hf),?_⟩⟩
  · intro S
    rw [hits,← e.countP_eq]
    exact p.bounds S
  intro S hs h
  exact p.reach S hs (fun f hf => h f (e.mem_iff.mp hf))

end QuaternionComplexity.Shape
