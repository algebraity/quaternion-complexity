import QuaternionComplexity.Imag.Escapes
import QuaternionComplexity.Imag.End7223
import QuaternionComplexity.Imag.End7232
import QuaternionComplexity.Imag.Check8111
import QuaternionComplexity.Imag.Check6334
import QuaternionComplexity.Imag.Check6303
import QuaternionComplexity.Imag.Check6402
import QuaternionComplexity.Imag.Check7223
import QuaternionComplexity.Imag.Check7232
import QuaternionComplexity.High.Optimal
import QuaternionComplexity.Witness.Imag6
import QuaternionComplexity.Witness.Imag7
import QuaternionComplexity.Witness.Imag8
import QuaternionComplexity.Witness.Imag9

/-! Sharp Pareto front for the product of two pure quaternions,
including its scalar coordinate. -/
namespace QuaternionComplexity
variable {n p g l r q : ℕ} {F : Type*} [Field F] [CharZero F]

namespace Imag

theorem safe7223 (hl : l ≤ 2) (hr : r ≤ 2) (hq : q ≤ 3) {d : D 7}
    (s : Stages d l r q) (e : Reduced d) : Safe cfg7223 e := by
  intro R h idx
  apply Bool.eq_false_iff.mpr
  intro a
  obtain ⟨f,hf,hf'⟩ := end7223 a
  exact exclude7223 s hl hr hq h hf hf'

theorem safe7232 (hl : l ≤ 2) (hr : r ≤ 3) (hq : q ≤ 2) {d : D 7}
    (s : Stages d l r q) (e : Reduced d) : Safe cfg7232 e := by
  intro R h idx
  apply Bool.eq_false_iff.mpr
  intro a
  obtain ⟨f,hf,hf'⟩ := end7232 a
  exact exclude7232 s hl hr hq h hf hf'

theorem bad_false {d : D n} (s : Stages d l r q) (h : Bad n l r q) : False := by
  rcases h with ⟨rfl,h⟩|⟨rfl,hl,h⟩|⟨rfl,hl,hr,hq⟩
  · rcases h with ⟨hl,hr,hq⟩|⟨hl,hq⟩|⟨hl,hq⟩
    · exact checked_bound (by decide) cover6 result6334 covers33 covers33 covers44
        hl hr hq (fun _ _ _ _ _ => rfl) s
    · exact checked_bound (by decide) cover6 result6303 covers33
        (unrestricted_covers (.inl rfl) r) covers43 hl le_rfl hq (fun _ _ _ _ _ => rfl) s
    exact checked_bound (by decide) cover6 result6402 covers34
      (unrestricted_covers (.inl rfl) r) covers42 hl le_rfl hq (fun _ _ _ _ _ => rfl) s
  · rcases h with ⟨hr,hq⟩|⟨hr,hq⟩
    · exact checked_bound (by decide) cover7 result7223 covers32 covers32 covers43
        hl hr hq (safe7223 hl hr hq) s
    exact checked_bound (by decide) cover7 result7232 covers32 covers33 covers42
      hl hr hq (safe7232 hl hr hq) s
  exact checked_bound (by decide) cover8 result8111 covers31 covers31 covers41
    hl hr hq (fun _ _ _ _ _ => rfl) s

end Imag

theorem imagProduct_bounds (h : BilinearAt (imagProduct (F := F)) p g) :
    (6 ≤ p ∧ 13 ≤ g) ∨ (7 ≤ p ∧ 11 ≤ g) ∨ (8 ≤ p ∧ 8 ≤ g) ∨ (9 ≤ p ∧ 5 ≤ g) := by
  obtain ⟨n,l,r,q,hl,hn,hg,d,s⟩ := Imag.budget h
  exact (Imag.reduce s hl hn hg).resolve_left (Imag.bad_false s)

theorem imagProduct_front (F : Type*) [Field F] [CharZero F] :
    IsFront (BilinearAt (imagProduct (F := F))) [(6,13),(7,11),(8,8),(9,5)] where
  realizes := by
    simp [Witness.imag6_attains F,Witness.imag7_attains F,Witness.imag8_attains F,
      Witness.imag9_attains F]
  covers := by
    intro p g h
    simpa using imagProduct_bounds h
  minimal := by simp

theorem imagProduct_14 (F : Type*) [Field F] [CharZero F] :
    OptimalTotal (BilinearAt (imagProduct (F := F))) 14 :=
  ⟨by intro p g h;have := imagProduct_bounds h;omega,9,5,Witness.imag9_attains F,rfl⟩

end QuaternionComplexity
