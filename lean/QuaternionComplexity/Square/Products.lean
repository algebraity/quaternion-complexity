import QuaternionComplexity.Projection
import QuaternionComplexity.Norm

/-! Three independent imaginary outputs disappear on the scalar axis
and on the pure subspace. The real part there still needs three products. -/
noncomputable section
namespace QuaternionComplexity.Sq
open MvPolynomial Finset

def rePoly : Pol 4 := X 0 * X 0 - X 1 * X 1 - X 2 * X 2 - X 3 * X 3
def ip (i : Fin 3) : Pol 4 := C 2 * (X 0 * X i.succ)
def realPart (x : Vec 4 ℚ) := x 0*x 0 - x 1*x 1 - x 2*x 2 - x 3*x 3
def imagPart (i : Fin 3) (x : Vec 4 ℚ) := 2 * (x 0*x i.succ)

theorem quad_re : quad rePoly = realPart := by
  funext x
  simp [rePoly,realPart]

theorem quad_ip (i : Fin 3) : quad (ip i) = imagPart i := by
  funext x
  simp [ip,imagPart]

structure Outputs (S : Set (Pol 4)) : Prop where
  re : Out S rePoly
  im : ∀ i, Out S (ip i)

def test (x : Vec 4 ℚ) : Prop := x 0 = 0 ∨ ∀ i : Fin 3, x i.succ = 0
abbrev zeroOn := Killed test

theorem ip_zero (i : Fin 3) : zeroOn (ip i) := by
  intro x hx
  rw [quad_ip]
  rcases hx with hx|hx
  · simp [imagPart,hx]
  · simp [imagPart,hx i]

theorem test_axis (i : Fin 4) : test (axis i) := by
  cases i using Fin.cases with
  | zero => right; intro j; simp [axis, (Fin.succ_pos j).ne]
  | succ i => left; simp [axis]

theorem real_axis (i : Fin 4) : realPart (axis i) = if i = 0 then 1 else -1 := by
  fin_cases i <;> norm_num [realPart,axis]

theorem real_axis_ne (i : Fin 4) : realPart (axis i) ≠ 0 := by
  rw [real_axis]
  split <;> norm_num

def pureMap : Vec 3 ℚ →ₗ[ℚ] Vec 4 ℚ where
  toFun := pureQ
  map_add' x y := by funext i; fin_cases i <;> simp [pureQ]
  map_smul' a x := by funext i; fin_cases i <;> simp [pureQ]

theorem test_pure (x : Vec 3 ℚ) : test (pureMap x) := .inl rfl

theorem definite (x : Vec 3 ℚ) (h : realPart (pureMap x) = 0) : x = 0 := by
  apply pairing_self_zero
  have he : realPart (pureMap x) = -pairing x x := by
    simp [pureMap,pureQ,realPart,pairing,Fin.sum_univ_succ]
    ring
  rwa [he,neg_eq_zero] at h

theorem imag_indep : LinearIndependent ℚ imagPart := by
  apply Fintype.linearIndependent_iff.mpr
  intro g h i
  let y : Vec 4 ℚ := Fin.cons 1 (axis i)
  have hz := congrFun h y
  simp [Finset.sum_apply,imagPart,y,axis,mul_ite] at hz
  exact hz

variable {m : ℕ} {S : Set (Pol 4)} {G P : Finset (Pol 4)}

theorem merges (t : Ledger zeroOn m S G P) (h : Outputs S) : 2 ≤ m := by
  have := t.definite pureMap (fun _ hr x => hr _ (test_pure x)) h.re
    (fun x h' => definite x (by rwa [quad_re] at h'))
  omega

structure Cover (P : Finset (Pol 4)) (k : ℕ) where
  term : Fin k → P
  coeff : Fin k → ℚ
  eqn : ∀ x, test x → ∑ i, coeff i * quad (term i).val x = realPart x

theorem cover (t : Ledger zeroOn m S G P) (h : Outputs S) :
    ∃ k, k+3 ≤ P.card ∧ Nonempty (Cover P k) := by
  let π : Fn 4 →ₗ[ℚ] ({x : Vec 4 ℚ // test x} → ℚ) := LinearMap.funLeft ℚ ℚ Subtype.val
  have hi : ∀ i, π (imagPart i) = 0 := by
    intro i
    funext x
    exact quad_ip i ▸ ip_zero i x.val x.property
  have hu (i) : imagPart i ∈ space P := by
    rw [← quad_ip]
    exact t.output_mem (h.im i)
  obtain ⟨k,hk,a,c,hc⟩ :=
    compress π (fun i : P => quad i.val) imagPart imag_indep hi hu (t.output_mem h.re)
  refine ⟨k, by simpa using hk, ⟨⟨a,c,?_⟩⟩⟩
  intro x hx
  have := congrFun hc (⟨x,hx⟩ : {x // test x})
  rw [quad_re,Finset.sum_apply] at this
  exact this

theorem Cover.lower {k : ℕ} (d : Cover P k) (t : Ledger zeroOn m S G P) : 3 ≤ k := by
  choose u hu v hv he using fun i => t.factor (d.term i).property
  suffices 3 ≤ Fintype.card (Fin k) by simpa
  apply rank_of_joint_kernel (fun i => (first (u i)).comp pureMap)
  intro x hx
  apply definite
  rw [← d.eqn _ (test_pure x)]
  apply sum_eq_zero
  intro i _
  have hi : lin (u i) (pureMap x) = 0 := hx i
  rw [he i,quad_mul (t.cc (hu i)) (t.cc (hv i))]
  simp [hi]

theorem products (t : Ledger zeroOn m S G P) (h : Outputs S) : 6 ≤ P.card := by
  obtain ⟨k,hk,⟨d⟩⟩ := cover t h
  have := d.lower t
  omega

theorem extract {F : Type*} [Field F] [CharZero F] {p g : ℕ}
    (h : GeneralAt (square (F := F)) p g) :
    ∃ m S G P, Ledger zeroOn m S G P ∧ Outputs S ∧ G.card + m ≤ g ∧ P.card ≤ p := by
  let f : Fin 4 → Pol 4 := ![rePoly,ip 0,ip 1,ip 2]
  have spec (x : Vec 4 ℚ) (i : Fin 4) :
      (eval x (f i) : F) = square (fun j => (x j : F)) i := by
    fin_cases i <;> norm_num [f,rePoly,ip,square,hamilton] <;> ring
  obtain ⟨S,hS,ho⟩ := h.trace f spec
  obtain ⟨m,G,P,l,hg,hp⟩ := hS.ledger zeroOn
  refine ⟨m,S,G,P,l,⟨ho 0,?_⟩,hg,hp⟩
  intro i
  fin_cases i
  · exact ho 1
  · exact ho 2
  · exact ho 3

end QuaternionComplexity.Sq
