import QuaternionComplexity.Shape.PlaceU9
import QuaternionComplexity.Shape.PlaceD9
import QuaternionComplexity.Shape.PlaceT10
import QuaternionComplexity.Shape.PlaceU10
import QuaternionComplexity.Shape.PlaceD10

/-! Every violation of the proposed three-stage bounds would give one
of the enumerated multisets of first factors over the field of three
elements. The two remaining stages still have to meet their budgets. -/
namespace QuaternionComplexity.Shape
open Imag Finset

variable {n l r q : ℕ} {d : H.Decomp n}

theorem reduced (s : Stages d l r q) (hl : 14-n ≤ r) (hr : r ≤ q)
    (hq : r+q ≤ 2*(14-n)+2) :
    ∃ (w : Weights (4+l)) (G : Graph (4+l)) (a : Labels n),
      Monotone w ∧ G.length = l ∧ (n = 10 → 7 ≤ (support w).card) ∧
      Nonempty (Plan a w G) ∧ Admits a := by
  obtain ⟨S,hb,hc,⟨e⟩⟩ := R3.bundle s
  obtain ⟨v,F,hg,hv,⟨p⟩⟩ := extract (d := d) s.left _ e.left
  obtain ⟨w,G,hw,hG,hc',p⟩ := p.sorted hg
  exact ⟨w,G,_,hw,hG,hc' ▸ hv,p,admission e ⟨r,q,hb,hc,hl,hl.trans hr,hq⟩⟩

theorem cover9 {d : H.Decomp 9} (s : Stages d 5 r q)
    (hl : 5 ≤ r) (hr : r ≤ q) (hq : r+q ≤ 12) : Listed 9 bags9 := by
  obtain ⟨w,G,a,hw,hG,_,⟨p⟩,ha⟩ := reduced s hl hr hq
  rcases lists9 p hw with rfl|rfl
  · exact place_u9 p hG ha
  exact place_d9 p hG ha

theorem cover10 {d : H.Decomp 10} (s : Stages d 4 r q)
    (hl : 4 ≤ r) (hr : r ≤ q) (hq : r+q ≤ 10) : Listed 10 bags10 := by
  obtain ⟨w,G,a,hw,hG,hc,⟨p⟩,ha⟩ := reduced s hl hr hq
  rcases lists10 p hw (hc rfl) with rfl|rfl|rfl
  · exact place_t10 p hG ha
  · exact place_u10 p hG ha
  exact place_d10 p hG ha

end QuaternionComplexity.Shape
