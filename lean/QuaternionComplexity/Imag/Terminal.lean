import QuaternionComplexity.Imag.Branch

/-! Once every product label is marked, test matrices either witness
a missing contribution or force output labels. The intersection of
the allowed output schedules must stay nonempty. -/
namespace QuaternionComplexity.Imag
open Finset

def word (data : ℕ) := data % 32768
def more (data : ℕ) := data >>> 15

def terminal (c : Config) (R : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, Z, data => if Z = 0 then data else 0
  | fuel+1, Z, data =>
    if Z = 0 then data else
    let z := word data
    if z = 0 then
      if c.exception R (word (more data)) then more (more data) else 0
    else
      let probe := packedProbe z
      let h := probe.nonzero &&& R
      if probe.result = 0 then 0 else
      if h = 0 then more data else
      if h = 2^h.log2 then
        terminal c R fuel (Z &&& c.out.col probe.result) (more data)
      else 0

variable {n : ℕ} {d : D n} {e : Reduced d} {R Z data fuel i : ℕ} {c : Config}

def Safe (c : Config) (e : Reduced d) :=
  ∀ R, e.Complete R → ∀ idx, c.exception R idx = false

theorem Reduced.Complete.forced (h : e.Complete R) {z : ℕ}
    (nz : (packedProbe z).result ≠ 0) {j}
    (eq : (packedProbe z).nonzero &&& R = 2^j) :
    ∃ t, e.pair t = j ∧ (packedProbe z).result = label (e.c t) := by
  have ej (t) (ht : Bit (packedProbe z).nonzero (e.pair t)) : e.pair t = j :=
    (bit_pow.mp (eq ▸ bit_and.mpr ⟨ht,h.covers t⟩)).symm
  obtain ⟨t,ht⟩ := test_hit e nz
  exact ⟨t,ej t ht,test_single e nz (fun i hi => h.inj ((ej i hi).trans (ej t ht).symm))⟩

theorem terminal_sound (safe : Safe c e) (h : e.Complete R)
    (fits : ∀ t, Bit (c.out.col (label (e.c t))) i) (hz : Bit Z i) :
    terminal c R fuel Z data = 0 := by
  induction fuel generalizing Z data with
  | zero => rw [terminal,ite_eq_right hz.ne]
  | succ k ih =>
    rw [terminal,ite_eq_right hz.ne]
    dsimp only
    split
    · simp [safe R h]
    split
    · rfl
    next ne =>
      split
      · next eq =>
        obtain ⟨t,ht⟩ := test_hit e ne
        exact ((bit_and.mpr ⟨ht,h.covers t⟩).ne eq).elim
      split
      · next eq =>
        obtain ⟨t,_,et⟩ := h.forced ne eq
        apply ih
        rw [et]
        exact bit_and.mpr ⟨hz,fits t⟩
      rfl

end QuaternionComplexity.Imag
