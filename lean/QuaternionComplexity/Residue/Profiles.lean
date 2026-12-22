import QuaternionComplexity.Residue.Join

/-! Multiplicities on the seven normalized rows. The singular-slice
argument rules out six of the twelve integer profiles. -/
noncomputable section
namespace QuaternionComplexity.R3
open Imag Finset

def freqA : Count := ![2,2,2,2,1,1,1]
def freqB : Count := ![2,2,2,2,0,0,3]
def freqC₀ : Count := ![3,1,2,2,1,0,2]
def freqC₁ : Count := ![1,3,2,2,1,0,2]
def freqC₂ : Count := ![2,2,3,1,0,1,2]
def freqC₃ : Count := ![2,2,1,3,0,1,2]

def Cases (w : Count) := w = freqA ∨ w = freqB ∨ w = freqC₀ ∨ w = freqC₁ ∨
  w = freqC₂ ∨ w = freqC₃

variable {n : ℕ} {d : H.Decomp n} (A : H.Frame d.a)

theorem count_ext (w : Count) : w = ![w 0,w 1,w 2,w 3,w 4,w 5,w 6] := by
  funext j;fin_cases j <;> rfl

theorem count_eq {w : Count} {a b c t p q z : ℕ} (ha : w 0 = a) (hb : w 1 = b)
    (hc : w 2 = c) (ht : w 3 = t) (hp : w 4 = p) (hq : w 5 = q) (hz : w 6 = z) :
    w = ![a,b,c,t,p,q,z] := by
  rw [← ha,← hb,← hc,← ht,← hp,← hq,← hz]
  exact count_ext _

theorem onlyA (hn : n = 11) (h : Supply d.b 3) : A.freq = freqA := by
  have e := A.profile hn h
  funext i
  rw [e i];fin_cases i <;> decide

set_option maxHeartbeats 2000000 in
theorem cases (hn : n = 11) : Cases A.freq := by
  obtain ⟨ht,hl,hr,hs,hs',ho,ho',ho₂,ho₃,hp,hp',hp₂,hp₃⟩ := A.counts hn
  by_cases h₀ : A.freq 6 = 1
  · exact .inl (by unfold freqA;apply count_eq <;> omega)
  right
  by_cases h₁ : A.freq 6 = 3
  · exact .inl (by unfold freqB;apply count_eq <;> omega)
  right
  have hz : A.freq 6 = 2 := by omega
  by_cases ha : 4 ≤ A.freq 0 + A.freq 4
  · exact .inl (by unfold freqC₀;apply count_eq <;> omega)
  right
  by_cases hb : 4 ≤ A.freq 1 + A.freq 4
  · exact .inl (by unfold freqC₁;apply count_eq <;> omega)
  right
  by_cases hc : 4 ≤ A.freq 2 + A.freq 5
  · exact .inl (by unfold freqC₂;apply count_eq <;> omega)
  by_cases hf : 4 ≤ A.freq 3 + A.freq 5
  · exact .inr (by unfold freqC₃;apply count_eq <;> omega)
  have small (i) : (A.other i).card ≤ 3 := by
    rw [A.other_size]
    fin_cases i <;> norm_num [H.Frame.leaf,H.Frame.elbow] <;> omega
  exfalso
  by_cases e : A.freq 0 + A.freq 4 = 2 ∧ A.freq 1 + A.freq 4 = 2
  · exact A.no_two_centers hz small 0 1 (by decide)
      (by rw [A.other_size];exact e.1) (by rw [A.other_size];exact e.2)
  apply A.no_two_centers hz small 2 3 (by decide) <;>
    rw [A.other_size] <;> norm_num [H.Frame.leaf,H.Frame.elbow] <;> omega

end QuaternionComplexity.R3
