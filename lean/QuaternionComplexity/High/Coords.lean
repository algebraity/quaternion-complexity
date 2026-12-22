import QuaternionComplexity.Hamilton.ThreeTerms
import QuaternionComplexity.Eleven.Cuts

/-! Coordinate restrictions. A term participates when its factor is
nonzero somewhere on the chosen coordinates. Zero terms can always
be left out. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset

abbrev Region := Finset (Fin 4)

variable {n : ℕ} {a : Fin n → V} {S T : Region} {v x : V} {i : Fin 4} {t : Fin n}

def On (S : Region) (v : V) := ∀ i ∉ S, v i = 0
def Pure (v : V) := ∃ i : Fin 4, On {i} v

def occurs (a : Fin n → V) (S : Region) : Finset (Fin n) :=
  {t | ∃ i ∈ S, a t i ≠ 0}

theorem mem_occurs : t ∈ occurs a S ↔ ∃ i ∈ S, a t i ≠ 0 := by simp [occurs]
theorem not_occurs : t ∉ occurs a S ↔ ∀ i ∈ S, a t i = 0 := by simp [mem_occurs]

@[simp] theorem singleton_occurs : t ∈ occurs a {i} ↔ a t i ≠ 0 := by simp [mem_occurs]

theorem On.mono (h : On S v) (hs : S ⊆ T) : On T v :=
  fun i hi => h i (fun e => hi (hs e))

theorem On.entry (h : On S v) (hi : v i ≠ 0) : i ∈ S :=
  by_contra fun he => hi (h i he)

theorem On.mul (h : On S v) (c : ℚ) : On S (c • v) := by
  intro i hi
  simp [h _ hi]

theorem On.add (h : On S v) (k : On S x) : On S (v+x) := by
  intro i hi
  simp [h _ hi,k _ hi]

theorem On.mix {u v w} (h : On S u) (k : On S v) (hm : Mix u v w) : On S w := by
  obtain ⟨a,b,_,_,rfl⟩ := hm.eqn
  exact (h.mul a).add (k.mul b)

theorem On.bar (h : On S v) : On S (H.bar v) := by
  intro i hi
  have e := h i hi
  fin_cases i <;> simp [H.bar,conjQ] at e ⊢ <;> assumption

theorem On.pairing (h : On S x) (hv : ∀ i ∈ S, v i = 0) : QuaternionComplexity.pairing v x = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases hi : i ∈ S
  · simp [hv _ hi]
  simp [h _ hi]

theorem on_basis (i : Fin 4) : On {i} (basis i) := by
  intro j hj
  simp at hj
  simp [basis,Ne.symm hj]

theorem on_axis (h : i ∈ S) : On S (axis i) := (on_basis i).mono (singleton_subset_iff.mpr h)

theorem On.eq_axis (h : On {i} v) : v = v i • (axis i : V) := by
  funext j
  by_cases e : i = j
  · simp [axis,e]
  simp [axis,e,h j (by simpa using Ne.symm e)]

theorem Pure.same (h : Pure v) (hi : v i ≠ 0) : On {i} v := by
  obtain ⟨j,hj⟩ := h
  rwa [mem_singleton.mp (hj.entry hi)]

theorem Pure.mul (h : Pure v) (c : ℚ) : Pure (c • v) := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j,hj.mul c⟩

theorem Pure.ne (h : ¬Pure v) : v ≠ 0 := by
  rintro rfl
  exact h ⟨0,fun _ _ => rfl⟩

theorem Pure.mixed {j} (h : i ≠ j) (hi : v i ≠ 0) (hj : v j ≠ 0) : ¬Pure v :=
  fun hv => h (mem_singleton.mp ((hv.same hj).entry hi))

def cut (S : Region) : Fin Sᶜ.card → V :=
  fun i => axis ((equivFin Sᶜ).symm i).val

theorem cut_flat : Flat (cut S) x ↔ On S x := by
  constructor
  · intro h i hi
    have e := h (equivFin Sᶜ ⟨i,mem_compl.mpr hi⟩)
    simpa [cut] using e
  intro h i
  rw [cut,axis_pairing]
  exact h _ (mem_compl.mp ((equivFin Sᶜ).symm i).property)

def place (S : Region) : Vec S.card ℚ →ₗ[ℚ] V where
  toFun x i := if hi : i ∈ S then x (equivFin S ⟨i,hi⟩) else 0
  map_add' x y := by funext i; by_cases h : i ∈ S <;> simp [h]
  map_smul' c x := by funext i; by_cases h : i ∈ S <;> simp [h]

theorem place_on (S : Region) (y) : On S (place S y) := fun i h => by simp [place,h]

theorem place_inj (S : Region) : Function.Injective (place S) := by
  intro x y h
  funext i
  have hi := congrFun h ((equivFin S).symm i).val
  simpa [place,((equivFin S).symm i).property] using hi

theorem on_off (a : Fin n → V) (h : On S x) : Off a (occurs a S) x :=
  fun _ h' => h.pairing (not_occurs.mp h')

theorem broad_pair (a : Fin n → V) (hs : S.card = 2) : Broad a (occurs a S) := by
  intro v
  obtain ⟨x,hx,he,hv⟩ := Flat.more (cut S) (by rw [card_compl,Fintype.card_fin,hs]) v
  exact ⟨x,hx,on_off _ (cut_flat.mp he),hv⟩

end QuaternionComplexity.H
