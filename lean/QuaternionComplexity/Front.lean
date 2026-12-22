import QuaternionComplexity.Model

namespace QuaternionComplexity

theorem front_pair {A : ℕ → ℕ → Prop} {a b c d : ℕ}
    (h : A a b) (k : A c d) (hac : a < c) (hdb : d < b)
    (hl : ∀ p g, A p g → (a ≤ p ∧ b ≤ g) ∨ (c ≤ p ∧ d ≤ g)) :
    IsFront A [(a,b),(c,d)] where
  realizes := by simpa using And.intro h k
  covers := by simpa using hl
  minimal := by simp [hac.not_ge,hdb.not_ge]

end QuaternionComplexity
