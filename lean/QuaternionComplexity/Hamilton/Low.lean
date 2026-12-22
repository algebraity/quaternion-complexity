import QuaternionComplexity.Eleven.Disconnected

namespace QuaternionComplexity
namespace H

variable {n l r q : ℕ} {d : Decomp n}

theorem eleven_gates (h : Supply d.a l) (hn : n = 11) : 3 ≤ l := by
  obtain ⟨B⟩ := bank h
  exact B.min_three hn

theorem low_bounds (s : Stages d l r q) (hl : l ≤ r) (hr : r ≤ q) :
    8 ≤ n ∧ (n = 8 → 6 ≤ l) ∧ (n = 9 → 5 ≤ l) ∧ (n = 10 → 4 ≤ l) ∧
      (n = 11 → 3 ≤ l) ∧ (n ≤ 10 → 38 ≤ 3*n+l+r+q) := by
  have a := rank d
  have b := eight_gates (d := d) s.left
  have c := nine_gates (d := d) s.left
  have e := ten_gates (d := d) s.left
  have f := eleven_gates (d := d) s.left
  exact ⟨a,b,c,e,f,by omega⟩

end H

variable {F : Type*} [Field F] [CharZero F] {p g : ℕ}

theorem hamilton_min_products (h : BilinearAt (hamilton (F := F)) p g) : 8 ≤ p := by
  obtain ⟨n,_,_,_,_,_,hp,_,d,_⟩ := H.budget h
  exact (H.rank d).trans hp

theorem hamilton_low (h : BilinearAt (hamilton (F := F)) p g) (hp : p ≤ 10) :
    34 ≤ 2*p + g ∧ 28 ≤ p + g := by
  obtain ⟨n,l,r,q,hl,hr,hp',hg,d,s⟩ := H.budget h
  have := H.low_bounds s hl hr
  omega

theorem hamilton_eleven_reduction (h : BilinearAt (hamilton (F := F)) 11 g)
    (hg : 11 + g < 28) : ∃ d : H.Decomp 11, Stages d 3 3 3 := by
  obtain ⟨n,l,r,q,hl,hr,hp,he,d,s⟩ := H.budget h
  have := H.low_bounds s hl hr
  have nn : n = 11 := by omega
  have h₁ : l = 3 := by omega
  have h₂ : r = 3 := by omega
  have h₃ : q = 3 := by omega
  subst n l r q
  exact ⟨d,s⟩

end QuaternionComplexity
