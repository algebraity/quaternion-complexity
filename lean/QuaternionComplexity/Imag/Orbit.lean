import QuaternionComplexity.Imag.Move

/-! Transport schedule assumptions to a representative of an orbit
of the test spaces. The orbit table records explicit words in the
two signed rotations. -/
noncomputable section
namespace QuaternionComplexity.Imag

variable {n l r q : ℕ} {d : D n} {P M : ℕ}

def spins : List Bool → U → U
  | [], x => x
  | b::bs, x => spins bs (spin b x)

theorem rotate (e : Reduced d) (s : Stages d l r q) (bs : List Bool) :
    ∃ d' : D n, Stages d' l r q ∧ ∃ e' : Reduced d',
      (∀ t, e'.a t = spins bs (e.a t)) ∧ (∀ t, e'.b t = spins bs (e.b t)) := by
  induction bs generalizing d with
  | nil => exact ⟨d,s,e,fun _ => rfl,fun _ => rfl⟩
  | cons b bs ih => exact ih (e.move b) (move_stages b s)

def send (m x : ℕ) := (m >>> (4*x)) % 16

def sendPair (m a : ℕ) := 14 * send m (a/14) + send m (a%14)

def maps (m M : ℕ) : ℕ → ℕ → Bool
  | 0, P => P == 0
  | k+1, P =>
    if P = 0 then true else
    let a := P.log2
    M.testBit (sendPair m a) && maps m M k (dropBits P (2^a))

theorem mapped {m k : ℕ} (h : maps m M k P) {a} (ha : Bit P a) :
    Bit M (sendPair m a) := by
  induction k generalizing P with
  | zero =>
    rw [maps,beq_iff_eq] at h
    exact (ha.ne h).elim
  | succ k ih =>
    rw [maps,ite_eq_right ha.ne] at h
    by_cases he : P.log2 = a
    · subst a; exact (Bool.and_eq_true _ _ |>.mp h).1
    exact ih (Bool.and_eq_true _ _ |>.mp h).2 (bit_drop.mpr ⟨ha,fun b => he (bit_pow.mp b)⟩)

structure Representative (P : ℕ) (R : List ℕ) : Prop where
  iso : ∃ bs m M, M ∈ R ∧ (∀ x : U, label (spins bs x) = send m (label x)) ∧
    ∀ a, Bit P a → Bit M (sendPair m a)

theorem Representative.transport {R} (h : Representative P R)
    (e : Reduced d) (s : Stages d l r q) (cover : e.CoversPairs P) :
    ∃ d' : D n, Stages d' l r q ∧ ∃ e' : Reduced d', ∃ M ∈ R, e'.CoversPairs M := by
  obtain ⟨bs,m,M,hM,he,hm⟩ := h.iso
  obtain ⟨d',s',f,ha,hb⟩ := rotate e s bs
  refine ⟨d',s',f,M,hM,?_⟩
  intro t
  have u := hm _ (cover t)
  rw [sendPair,e.left_label,e.right_label] at u
  rw [Reduced.pair,index,ha,hb,he,he]
  exact u

def matchList (code : ℕ → ℕ) (R : List ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | _::_, [] => false
  | P::Ps, z::zs =>
    (z%32 < 24) && (z/32 < R.length) &&
    maps (code (z%32)) (R[z/32]?.getD 0) 196 P && matchList code R Ps zs

theorem matchList_sound {code : ℕ → ℕ} (he : ∀ i < 24, ∃ bs, ∀ x : U,
      label (spins bs x) = send (code i) (label x))
    {R L Z} (h : matchList code R L Z) : ∀ P ∈ L, Representative P R := by
  induction L generalizing Z with
  | nil => simp
  | cons P Ps ih =>
    cases Z with
    | nil => simp [matchList] at h
    | cons z zs =>
      rw [matchList] at h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨⟨hi,hj⟩,hm⟩,h⟩ := h
      obtain ⟨bs,hb⟩ := he _ hi
      rw [List.getElem?_eq_getElem hj] at hm
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨bs,_,R[z/32],List.getElem_mem hj,hb,fun _ ha => mapped hm ha⟩
      exact ih h x hx

end QuaternionComplexity.Imag
