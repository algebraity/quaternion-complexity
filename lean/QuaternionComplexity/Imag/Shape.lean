import QuaternionComplexity.Imag.Marked

/-! Select three coordinates on each of the two small stages. For the
second family the output is one of those stages. -/
namespace QuaternionComplexity.Imag

variable {m : ℕ}

def Sparse (m : ℕ) (a : Fin 7 → ℕ) (i j k : Fin m) (p q : Fin 7) :=
  DistinctMix m a i j k ∧
  (pt m (a 1) i = 0 ∧ pt m (a 2) i = 0 ∧ pt m (a 4) i = 0 ∧ pt m (a p) i = 0) ∧
  (pt m (a 0) j = 0 ∧ pt m (a 2) j = 0 ∧ pt m (a 3) j = 0 ∧ pt m (a q) j = 0) ∧
  (pt m (a 0) k = 0 ∧ pt m (a 1) k = 0 ∧ pt m (a 5) k = 0 ∧ pt m (a 6) k = 0)

instance (m : ℕ) (a : Fin 7 → ℕ) (i j k : Fin m) (p q : Fin 7) :
    Decidable (Sparse m a i j k p q) := by unfold Sparse;infer_instance

def Shape7223 (f : Marks) :=
  Sparse 3 (first f) 0 1 2 6 5 ∧ Sparse 3 (second f) 0 1 2 5 6

def Shape7232 (f : Marks) :=
  Sparse 3 (first f) 0 2 1 6 5 ∧ Sparse 4 (third f) 3 1 0 5 6

instance (f : Marks) : Decidable (Shape7223 f) := by unfold Shape7223;infer_instance
instance (f : Marks) : Decidable (Shape7232 f) := by unfold Shape7232;infer_instance

end QuaternionComplexity.Imag
