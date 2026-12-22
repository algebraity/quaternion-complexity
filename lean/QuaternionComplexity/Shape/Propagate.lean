import QuaternionComplexity.Shape.Source

/-! A script orders the vertices by successive completions of triples.
The geometric checks are independent of the binary choices in the
script. The two branches always cover the actual reduced gate. -/
namespace QuaternionComplexity.Shape
open Imag Finset

abbrev Steps (N : ℕ) := List (Fin N × Fin N × Fin N)

variable {n N : ℕ} {G : Graph N} {S : Mask N} {w : Weights N}
  {f : Fin N → W} {v : Labels N} {l : Steps N} {b t : Book} {c path : ℕ}

def checks (G : Graph N) : Steps N → Mask N → Bool
  | [], S => decide (S = univ)
  | (i,j,k)::l, S =>
    decide (i ∈ S ∧ j ∈ S ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ {i,j,k} ∈ G) &&
    checks G l (insert k S)

def put (v : Labels N) (i j k : Fin N) (s : Bool) : Labels N :=
  fun a => if a = k then join4 (v i) (v j) s else v a

def run (t b : Book) (w : Weights N) (c : ℕ) : Steps N → ℕ → Labels N → Bool
  | [], d, v => accept t b w v (fieldAt 18 c d)
  | (i,j,k)::l, d, v =>
    run t b w c l (2*d) (put v i j k false) &&
    run t b w c l (2*d+1) (put v i j k true)

def Knows (f : Fin N → W) (S : Mask N) (v : Labels N) :=
  ∀ i ∈ S, label (f i) = v i

theorem Knows.put {i j k} (h : Knows f S v) (hi : i ∈ S) (hj : j ∈ S)
    (h₁ : i ≠ j) (h₂ : i ≠ k) (h₃ : j ≠ k) (hg : Gate f {i,j,k}) :
    ∃ s, Knows f (insert k S) (put v i j k s) := by
  obtain ⟨s,hs⟩ := (hg.link h₁ h₂ h₃).value
  refine ⟨s,?_⟩
  intro a ha
  rcases mem_insert.mp ha with rfl|ha
  · simp [Shape.put,hs,h _ hi,h _ hj]
  by_cases e : a = k
  · simp [Shape.put,e,hs,h _ hi,h _ hj]
  simp [Shape.put,e,h _ ha]

theorem propagate {τ : Fin n → Fin N} (ht : t.Good) (hw : w = weight τ)
    (hg : ∀ e ∈ G, Gate f e) (ha : Admits (label ∘ f ∘ τ)) (h : Knows f S v)
    (hc : checks G l S) (hr : run t b w c l path v) : Listed n b := by
  induction l generalizing S v path with
  | nil =>
    rw [checks,decide_eq_true_eq] at hc
    subst S
    have e : label ∘ f = v := funext fun i => h i (mem_univ _)
    rw [← Function.comp_assoc,e] at ha
    exact accept_sound ht hw ha hr
  | cons step l ih =>
    obtain ⟨i,j,k⟩ := step
    rw [checks,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hi,hj,h₁,h₂,h₃,hg'⟩,hc⟩ := hc
    rw [run,Bool.and_eq_true] at hr
    obtain ⟨s,hs⟩ := h.put hi hj h₁ h₂ h₃ (hg _ hg')
    cases s with
    | false => exact ih hs hc hr.1
    | true => exact ih hs hc hr.2

variable [NeZero N]

def port (N : ℕ) [NeZero N] (c i : ℕ) := Fin.ofNat N (entry c i)
def sources (N : ℕ) [NeZero N] (c : ℕ) : Fin 4 → Fin N := fun i => port N c i
def script (N : ℕ) [NeZero N] (c : ℕ) : Steps N :=
  (List.range (N-4)).map fun j =>
    (port N c (4+3*j),port N c (5+3*j),port N c (6+3*j))

def init (s : Fin 4 → Fin N) : Labels N :=
  fun i => if i = s 0 then 1 else if i = s 1 then 3 else if i = s 2 then 9 else 27

def place (t b : Book) (w : Weights N) (G : Graph N) (U : Mask N) (c : ℕ) : Bool :=
  if c < 512 then stranded G U (unpack N c) else
    let s := sources N c
    decide (univ.image s = U) &&
    decide (∀ i, init s (s i) = 3^i.val) &&
    checks G (script N c) U &&
    run t b w (c >>> 80) (script N c) 0 (init s)

theorem place_sound {a : Labels n} (p : Plan a w G) (ha : Admits a) (ht : t.Good)
    (e : place t b w G (univ.image p.s) c) : Listed n b := by
  unfold place at e
  split at e
  · exact (p.generated _ e).elim
  simp only [Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨⟨⟨hv,hi⟩,hc⟩,hr⟩ := e
  obtain ⟨f,hv',hg,hf⟩ := p.order ha hv
  refine propagate ht p.counts hg hf ?_ hc hr
  intro j hj
  rw [← hv] at hj
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  rw [hv',axis_label (.inr rfl),hi]

def placements (t b : Book) (w : Weights N) (d : Counts) (E : Raw) (c : ℕ) :=
  checkAll 656 ((List.range (2^N)).filter fun m => entry d.card m == 4) c
    fun u => place t b w (decode N E) (unpack N u)

theorem placements_sound {a : Labels n} {d : Counts} {E : Raw} (hd : d.Valid w)
    (ht : t.Good) (h : placements t b w d E c)
    (p : Plan a w (decode N E)) (ha : Admits a) : Listed n b := by
  let S := univ.image p.s
  have he : entry d.card (pack S) = 4 := by
    have e := (hd ⟨_,pack_lt S⟩).1
    rw [unpack_pack] at e
    exact e.symm.trans p.source_count
  obtain ⟨z,hz⟩ := checkAll.sound h
    (List.mem_filter.mpr ⟨List.mem_range.mpr (pack_lt S),beq_iff_eq.mpr he⟩)
  simp only [unpack_pack] at hz
  exact place_sound p ha ht hz

end QuaternionComplexity.Shape
