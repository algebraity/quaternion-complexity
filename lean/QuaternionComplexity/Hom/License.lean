import QuaternionComplexity.Hom.Lookup
import QuaternionComplexity.Hom.Rigid

/-! A bit below 41 records a linear direction. Bits 41, 42 and 43
record previously computed diagonal outputs. The low bit also
distinguishes a dictionary entry from a missing key. -/
namespace QuaternionComplexity.Hom
open Imag Finset

structure License (A : Finset ℕ) (U : Finset (Fin 3)) (m : ℕ) : Prop where
  valid : m ≠ 0
  has : ∀ j < 41, Bit m j → j ∈ A
  skips : ∀ j ∈ U, ¬Bit m (41+j.val)

structure Admitted (A : Finset ℕ) (U : Finset (Fin 3)) (q : Q) : Prop where
  fee : License A U (lookup q)
  pairs : ∀ d, allowed d (lookup q) (lookup (target (corner d) - q)) = true

variable {A : Finset ℕ} {U : Finset (Fin 3)} {q r : Q} {m n : ℕ} {j : Fin 9} {d : Fin 3}
  {c : K} {S : Set Signal} {G P : Finset Signal} {u : Signal}

theorem License.merge (p : License A U m) (s : License A U n) :
    License A U (m ||| n) where
  valid := by
    intro e
    have h := bit_or.mpr (Or.inl (show Bit m m.log2 from Nat.testBit_log2 p.valid) :
      Bit m m.log2 ∨ Bit n m.log2)
    exact h.ne e
  has i hi h := (bit_or.mp h).elim (p.has i hi) (s.has i hi)
  skips i hi h := (bit_or.mp h).elim (p.skips i hi) (s.skips i hi)

theorem License.accept (p : License A U m) (h : checked q m) (hc : c ≠ 0) :
    Admitted A U (c • q) := by
  simp only [checked,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨e,f⟩,t⟩ := h
  have pair (d : Fin 3) : allowed d m (lookup (target (corner d) - q)) = true ∧
      allowed d m (lookup (target (corner d) - -q)) = true := by
    simpa using t d.val d.isLt
  rcases (show ∀ a : K, a ≠ 0 → a = 1 ∨ a = -1 by decide) c hc with rfl|rfl
  · rw [one_smul]
    exact ⟨e.symm ▸ p,fun d => by rw [e]; exact (pair d).1⟩
  rw [neg_one_smul]
  exact ⟨f.symm ▸ p,fun d => by rw [f]; exact (pair d).2⟩

theorem License.goal (base : axes ⊆ A) (h : ∀ d ∈ U, corner d ≠ j) :
    License A U (goalMask j) where
  valid := (show ∀ i, goalMask i ≠ 0 by decide) j
  has i hi p := base ((show ∀ k, ∀ a : Fin 41, Bit (goalMask k) a → a.val ∈ axes by
    decide +kernel) j ⟨i,hi⟩ p)
  skips i hi p := h i hi ((show ∀ k i, Bit (goalMask k) (41+i.val) → corner i = k by
    decide +kernel) j i p)

theorem License.product {i k} (base : axes ⊆ A) (hi : i ∈ A) (hk : k ∈ A)
    (bi : i < 41) (bk : k < 41) : License A U (sourceMask i k) := by
  have zero := base (show 0 ∈ axes by decide)
  have single : License A U 1 := by
    refine ⟨one_ne_zero,?_,?_⟩
    · intro z _ hz
      rw [← pow_zero (2 : ℕ),bit_pow] at hz
      rwa [← hz]
    intro j _ p
    rw [← pow_zero (2 : ℕ),bit_pow] at p
    omega
  have pow {z} (hz : z ∈ A) (bz : z < 41) : License A U (2^z) := by
    refine ⟨pow_ne_zero _ (by decide),?_,?_⟩
    · intro t _ h
      rwa [← bit_pow.mp h]
    intro j _ p
    rw [bit_pow] at p
    omega
  unfold sourceMask
  split
  · exact single
  exact (single.merge (pow hi bi)).merge (pow hk bk)

theorem admit_product {x y : W} (base : axes ⊆ A) (hx : label x ∈ A) (hy : label y ∈ A)
    (h : pairing x y = 0) (hc : c ≠ 0) : Admitted A U (c • outer x y) := by
  have sm := (show Small 4 from .inr rfl)
  have i : label x < 41 := Nat.lt_succ_of_le (canonical sm x).1
  have j' : label y < 41 := Nat.lt_succ_of_le (canonical sm y).1
  obtain ⟨a,ha,ex⟩ := canon_smul sm x
  obtain ⟨b,hb,ey⟩ := canon_smul sm y
  have o : pairing (pt 4 (label x)) (pt 4 (label y)) = 0 := by
    rw [ex,ey,pairing_smul_left,pairing_smul_right] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha)).resolve_left hb
  have e : outer x y = (a*b) • outer (pt 4 (label x)) (pt 4 (label y)) := by
    calc
      _ = outer (a • pt 4 (label x)) (b • pt 4 (label y)) := congrArg₂ outer ex ey
      _ = _ := by funext k;fin_cases k <;> simp [outer,mixed] <;> ring
  rw [e,← mul_smul]
  exact (License.product base hx hy i j').accept
    (check_products ⟨_,i⟩ ⟨_,j'⟩ o) (mul_ne_zero hc (mul_ne_zero ha hb))

theorem Tight.allowOperand (h : Tight S G P) (hu : u ∈ S) (zero : u.1 = 0)
    (old : Avoids (U.image corner) u) (hc : c ≠ 0) :
    Admitted (lineSet G) U (c • quadK u) := by
  rcases h.origin hu zero with ⟨i,t⟩|prod
  · have pre : ∀ d ∈ U, corner d ≠ i := by
      intro d hd e
      exact old _ (mem_image.mpr ⟨d,hd,e⟩) t
    have fee := License.goal (axes_lineSet (G := G)) pre
    rcases t.reduced with e|e
    · rw [e]
      exact fee.accept (check_goals i) hc
    rw [e,smul_neg,← neg_smul]
    exact fee.accept (check_goals i) (neg_ne_zero.mpr hc)
  have ht := traceless h.run h.outputs h.prod prod
  obtain ⟨_,hx,_,hy,rfl⟩ := h.run.factor prod
  rw [outer_eq (h.run.reds hx) (h.run.reds hy)]
  exact admit_product axes_lineSet (h.run.known hx) (h.run.known hy)
    (trace_zero (h.run.reds hx) (h.run.reds hy) ht) hc

theorem Admitted.result (a : Admitted A U q) (b : Admitted A U r) (hd : d ∈ U)
    (e : q+r = target (corner d)) : ∃ m ∈ recipes d, License A U m := by
  have test := a.pairs d
  rw [← e,add_sub_cancel_left] at test
  have pay := a.fee.merge b.fee
  simp only [allowed,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at test
  exact ⟨_,(test.resolve_left (not_or.mpr ⟨b.fee.valid,pay.skips d hd⟩)),pay⟩

end QuaternionComplexity.Hom
