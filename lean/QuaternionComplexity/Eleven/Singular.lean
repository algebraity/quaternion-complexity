import QuaternionComplexity.Hamilton.Transfer
import QuaternionComplexity.Eleven.Profiles

/-! Two common terms on two tight slices. If every one of four
independent slices has at most three terms outside this pair, the
singular-parameter lemma gives a contradiction. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset

variable {n : ℕ} {d : Decomp n} {x : V} {W : Finset (Fin n)} {s t : Fin n}

theorem Tight.scalar (h : Tight d x W) (hs : s ∈ W) (ht : t ∈ W) (ne : s ≠ t) :
    ScalarSlice (pairing (d.a s) x • d.c s) (pairing (d.a t) x • d.c t) (d.b s) (d.b t) x := by
  have e (i j : Fin n) : pairing (K (pairing (d.a i) x • d.c i) x) (d.b j) =
      pairing (d.a i) x * pairing (K (d.b j) (d.c i)) x := by
    rw [smul_K,pairing_smul_left,cyclic (d.b j)]
  exact ⟨by rw [e,h.orthogonal ht hs ne.symm,mul_zero],
    by rw [e,h.orthogonal hs ht ne,mul_zero],by rw [e,e,h.diagonal hs,h.diagonal ht],
    by rw [e,h.diagonal hs]; exact pairing_self_ne h.ne⟩

theorem residual (d : Decomp n) (ne : s ≠ t) (hw : W.card ≤ 3)
    (h : ∀ i ∉ W, i ≠ s → i ≠ t → pairing (d.a i) x = 0) :
    ∃ y ≠ 0, K x y = correction (pairing (d.a s) x • d.c s) (pairing (d.a t) x • d.c t)
      (d.b s) (d.b t) y := by
  obtain ⟨y,hy,hz⟩ := exists_perp (fun i : W => d.b i.val) (by rw [Fintype.card_coe]; omega)
  refine ⟨y,hy,?_⟩
  funext k
  rw [← d.eval]
  have e : ∑ i, pairing (d.a i) x * pairing (d.b i) y * d.c i k =
      ∑ i ∈ ({s,t} : Finset (Fin n)), pairing (d.a i) x * pairing (d.b i) y * d.c i k := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ hi
    simp at hi
    by_cases he : i ∈ W
    · have : pairing (d.b i) y = 0 := hz ⟨i,he⟩
      simp [this]
    simp [h i he hi.1 hi.2]
  rw [e]
  simp [ne,correction]
  ring

namespace Frame

variable (A : Frame d.a)

def coordIso : V ≃ₗ[ℚ] V := LinearEquiv.ofBijective A.coords A.bijective

def dual (x : V) := A.coordIso.symm x

@[simp] theorem coords_dual (x : V) : A.coords (A.dual x) = x :=
  A.coordIso.apply_symm_apply x

theorem dual_ne (i) : A.dual (axis i) ≠ 0 := by
  intro he
  have h := A.coords_dual (axis i)
  rw [he,map_zero] at h
  have hh := congrFun h i
  simp [axis] at hh

theorem dual_indep {i j : Fin 4} (hij : i ≠ j) :
    Independent (A.dual (axis i)) (A.dual (axis j)) := by
  intro a b h
  have hh := congrArg A.coords h
  simp only [map_add,map_smul,coords_dual,map_zero] at hh
  exact ⟨by simpa [axis,hij.symm] using congrFun hh i,by simpa [axis,hij] using congrFun hh j⟩

theorem dual_perp {u : V} (h : ∀ i, pairing u (A.dual (axis i)) = 0) : u = 0 := by
  have e : u = ∑ i, A.coords u i • A.dual (axis i) := by
    apply A.bijective.1
    simp only [map_sum,map_smul,coords_dual,axis_sum]
  apply pairing_self_zero
  change innerLin u u = 0
  calc
    _ = innerLin u (∑ i, A.coords u i • A.dual (axis i)) := congrArg (innerLin u) e
    _ = 0 := by simp only [map_sum,map_smul,innerLin_apply,h,smul_zero,sum_const_zero]

def leaf (i : Fin 4) : Label := i.castLE (by decide)
def elbow (i : Fin 4) : Label := if i.val < 2 then 4 else 5

def other (i : Fin 4) := A.atTags {leaf i,elbow i}

theorem other_size (i : Fin 4) : (A.other i).card = A.freq (leaf i) + A.freq (elbow i) := by
  rw [other,A.count,sum_insert (by fin_cases i <;> decide),sum_singleton]

theorem center (hs : A.tag s = 6) (i : Fin 4) :
    pairing (d.a s) (A.dual (axis i)) = A.amp s := by
  rw [A.eval,hs,A.coords_dual]
  fin_cases i <;> simp [values,axis]

theorem outside (h : A.atTags {6} = {s,t}) (i : Fin 4)
    (k : Fin n) (hk : k ∉ A.other i) (ks : k ≠ s) (kt : k ≠ t) :
    pairing (d.a k) (A.dual (axis i)) = 0 := by
  have h₁ : A.tag k ≠ 6 := by
    have : k ∉ A.atTags {6} := by rw [h]; simp [ks,kt]
    simpa using this
  rw [A.eval,A.coords_dual]
  apply mul_eq_zero_of_right
  simp only [other,mem_tags,mem_insert,mem_singleton] at hk
  generalize A.tag k = l at *
  fin_cases i <;> fin_cases l <;> norm_num [leaf,elbow,values,axis] at *

end Frame
end QuaternionComplexity.H
