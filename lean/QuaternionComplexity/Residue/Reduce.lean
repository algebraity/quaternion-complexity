import QuaternionComplexity.Residue.Spot
import QuaternionComplexity.Hamilton.Tight

/-! Reduction of tight quaternion slices. The two opposite directions
are charged to the actual rational stages before reduction. -/
namespace QuaternionComplexity.R3
open Imag

variable {x y : H.V} {u v : W} {l r q n : ℕ} {d : H.Decomp n} {s : Scope}

theorem reduce_sub (a : Reduce x u) (b : Reduce y v) : Reduce (x-y) (u-v) :=
  fun i => (a i).sub (b i)

theorem reduce_neg (a : Reduce x u) : Reduce (-x) (-u) :=
  fun i => (a i).neg

theorem reduce_pair (a : Reduce x u) (b : Reduce y v) :
    Mod3 (pairing x y) (pairing u v) := Mod3.sum _ fun i => (a i).mul (b i)

theorem reduce_prod (a : Reduce x u) (b : Reduce y v) : Reduce (H.K x y) (prod u v) := by
  intro i
  fin_cases i <;>
    simp only [H.K,H.bar,LinearMap.coe_mk,AddHom.coe_mk,prod,conjQ,hamilton,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
      Fin.zero_eta,Fin.reduceFinMk] <;>
    repeat' first | apply Mod3.neg | apply Mod3.add | apply Mod3.sub |
      exact (a _).mul (b _)

theorem Held.raise {A : Set W} (h : Held A l) (hk : l ≤ r) : Held A r := by
  induction hk with
  | refl => exact h
  | step _ ih =>
    obtain ⟨S,p,h⟩ := ih
    have e := Ready.of_mem (p.axes 0)
    refine ⟨_,p.gate e e,?_⟩
    intro u hu
    rcases h u hu with h|⟨x,hx,he⟩
    · exact .inl h
    exact .inr ⟨_,hx.mono (Set.subset_insert _ _),he⟩

def cloud (b : Fin n → W) : Set W := {v | ∃ i, ∃ a : K, v = a • b i}

theorem descend {b : Fin n → H.V} (h : Supply b r) :
    ∃ f, (∀ i, Reduce (b i) (f i)) ∧ Held (cloud f) r := by
  obtain ⟨f,hf,_⟩ := Catalog.extract (.inr rfl) (unrestricted_covers (.inr rfl) r) h le_rfl
  obtain ⟨S,p,hb⟩ := h
  refine ⟨f,hf,S,p,?_⟩
  rintro v ⟨i,a,rfl⟩
  rcases (show ∀ t : K, t = 0 ∨ t = 1 ∨ t = -1 by decide) a with rfl|rfl|rfl
  · exact .inl (zero_smul ..)
  · rw [one_smul];exact .inr ⟨_,hb i,hf i⟩
  exact .inr ⟨_,(hb i).scale (.weight .neg),Reduce.scale Mod3.one.neg (hf i)⟩

structure Bundle (d : H.Decomp n) (s : Scope) where
  a : Fin n → W
  b : Fin n → W
  c : Fin n → W
  left : ∀ i, Reduce (d.a i) (a i)
  right : ∀ i, Reduce (d.b i) (b i)
  out : ∀ i, Reduce (d.c i) (c i)
  holds : ∀ i (z : K), s.holds ⟨b i,z • c i⟩

theorem bundle (h : Stages d l r q) :
    ∃ s, Held s.L r ∧ Held s.R q ∧ Nonempty (Bundle d s) := by
  obtain ⟨a,ha,_⟩ := descend h.left
  obtain ⟨b,hb,hl⟩ := descend h.right
  obtain ⟨c,hc,hr⟩ := descend h.output
  exact ⟨⟨_,_⟩,hl,hr,⟨⟨a,b,c,ha,hb,hc,fun i z =>
    ⟨⟨i,1,(one_smul K _).symm⟩,⟨i,z,rfl⟩⟩⟩⟩⟩

namespace Bundle

variable (e : Bundle d s) {S : Finset (Fin n)} {i j : Fin n}

def spot (i : Fin n) (z : K) : Spot := ⟨e.b i,z • e.c i⟩

theorem on (h : H.Tight d x S) (a : Reduce x u) (hi : i ∈ S)
    {z} (hz : Mod3 (pairing (d.a i) x) z) : On u (e.spot i z) := by
  have r := hz.mul (reduce_pair (reduce_prod (e.right i) (e.out i)) a)
  rw [h.diagonal hi] at r
  have he : tri u (e.b i) (z • e.c i) = z * tri u (e.b i) (e.c i) := by
    simpa using tri_scale u (e.b i) (e.c i) 1 z
  exact he.trans (r.unique (reduce_pair a a))

theorem apart (h : H.Tight d x S) (a : Reduce x u) (hi : i ∈ S) (hj : j ∈ S)
    (ne : i ≠ j) (z t) : Apart u (e.spot i z) (e.spot j t) := by
  have side {k l} (hk : k ∈ S) (hl : l ∈ S) (kl : k ≠ l) (w : K) :
      tri u (e.b k) (w • e.c l) = 0 := by
    have r := reduce_pair (reduce_prod (e.right k) (e.out l)) a
    rw [h.orthogonal hk hl kl] at r
    have eq : tri u (e.b k) (e.c l) = 0 := r.unique Mod3.zero
    simpa [eq] using tri_scale u (e.b k) (e.c l) 1 w
  exact ⟨side hi hj ne t,side hj hi ne.symm z⟩

end Bundle
end QuaternionComplexity.R3
