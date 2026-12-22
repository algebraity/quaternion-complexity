import QuaternionComplexity.Slice.Sound
import QuaternionComplexity.Shape.Bags

/-! Adjacent ranges of verified certificates cover the entire book.
The final length is checked against the same book used for placement. -/
namespace QuaternionComplexity.Slice
open Shape

def Passed (n : ℕ) (B : Book) (i : ℕ) := ∃ z, instanceAt n B i z = true
def Batch (n : ℕ) (B : Book) (lo hi : ℕ) := ∀ i, lo ≤ i → i < hi → Passed n B i

variable {n i j k : ℕ} {B : Book}

theorem done (n : ℕ) (B : Book) (i : ℕ) : Batch n B i i :=
  fun _ h h' => (Nat.not_le_of_gt h' h).elim

theorem Passed.cons (h : Passed n B i) (t : Batch n B (i+1) j) : Batch n B i j := by
  intro a ha hb
  rcases ha.eq_or_lt with rfl|e
  · exact h
  exact t a e hb

theorem Batch.append (a : Batch n B i j) (b : Batch n B j k) : Batch n B i k := by
  intro x hx hy
  rcases lt_or_ge x j with h|h
  · exact a x hx h
  exact b x h hy

theorem Batch.excludes (h : Batch n B 0 B.size) (hn : 9 ≤ n) (hu : n < 16) : ¬ Listed n B :=
  unlisted hn hu (fun i hi => h i (Nat.zero_le _) hi)

end QuaternionComplexity.Slice
