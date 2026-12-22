import QuaternionComplexity.Shape.Mask

/-! Append one undirected gate. A certificate either gives a violated cut
or maps the enlarged graph to a listed representative by a permutation
of the vertices preserving all occurrence counts. -/
namespace QuaternionComplexity.Shape
open Imag Finset

variable {n N k : ℕ} {a : Labels n} {w : Weights N} {E F : Raw}
  {L M : List Raw} {t : Counts}

def Can (a : Labels n) (w : Weights N) (E : Raw) (k : ℕ) :=
  ∃ G : Graph N, G.length = k ∧ Nonempty (Plan a w (decode N E ++ G))

def SomeGraph (a : Labels n) (w : Weights N) (L : List Raw) (k : ℕ) :=
  ∃ E ∈ L, Can a w E k

theorem Plan.start {G : Graph N} (p : Plan a w G) (hk : G.length = k) :
    SomeGraph a w [[]] k := ⟨[],by simp,G,hk,⟨p⟩⟩

theorem SomeGraph.finish (h : SomeGraph a w L 0) :
    ∃ E ∈ L, Nonempty (Plan a w (decode N E)) := by
  obtain ⟨E,hE,G,hG,p⟩ := h
  rw [List.length_eq_zero_iff.mp hG,List.append_nil] at p
  exact ⟨E,hE,p⟩

theorem Can.allowed (h : Can a w E k) : Allowed n w (decode N E) := by
  obtain ⟨_,_,⟨p⟩⟩ := h
  exact p.bounds.take

theorem Can.add (h : Can a w E (k+1)) (ht : t.Valid w) :
    ∃ m ∈ t.options N, Can a w (m::E) k := by
  obtain ⟨_ | ⟨e,G⟩,hk,⟨p⟩⟩ := h
  · simp at hk
  have hg := (p.gates e (by simp)).size
  refine ⟨pack e,Counts.includes ht hg,G,by simpa using hk,?_⟩
  simp only [decode,List.map_cons,unpack_pack,List.cons_append]
  exact p.perm List.perm_middle

theorem Can.change (h : Can a w E k) (π : Equiv.Perm (Fin N))
    (hw : ∀ i, w (π i) = w i) (hf : (E.map (send π)).Perm F) : Can a w F k := by
  obtain ⟨G,hG,⟨p⟩⟩ := h
  obtain ⟨u⟩ := p.move π hw
  have eq : rename π (decode N E ++ G) = decode N (E.map (send π)) ++ rename π G := by
    rw [← rename_decode,rename,List.map_append];rfl
  rw [eq] at u
  exact ⟨rename π G,by simpa [rename],u.perm ((hf.map _).append_right _)⟩

def vertex (u : ℕ) (i : Fin N) : Fin N :=
  if h : entry u i.val < N then ⟨_,h⟩ else i

def matchGraph (w : Weights N) (E F : Raw) (u : ℕ) : Bool :=
  (List.finRange N).all (fun i => vertex (u >>> 36) (vertex u i) == i &&
    w (vertex u i) == w i) && decide ((E.map (send (vertex (N := N) u))).Perm F)

theorem Can.matchGraph {u} (h : Can a w E k) (hm : matchGraph w E F u) :
    Can a w F k := by
  simp only [Shape.matchGraph,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,
    List.mem_finRange,forall_true_left,decide_eq_true_eq] at hm
  have inv : Function.LeftInverse (vertex (u >>> 36)) (vertex (N := N) u) :=
    fun i => (hm.1 i).1
  exact h.change (Equiv.ofBijective _ ⟨inv.injective,Finite.surjective_of_injective inv.injective⟩)
    (fun i => (hm.1 i).2) hm.2

def step (n : ℕ) (t : Counts) (w : Weights N) (M : List Raw) (E : Raw) (c : ℕ) : Bool :=
  if c < 512 then t.violates N n E c else
    match M[c%256]? with
    | some F => matchGraph w E F (c >>> 8)
    | none => false

theorem Can.step {c : ℕ} (h : Can a w E k) (ht : t.Valid w)
    (hc : step n t w M E c) : SomeGraph a w M k := by
  unfold Shape.step at hc
  split at hc
  · exact (Counts.excludes ht h.allowed hc).elim
  split at hc
  · next F he => exact ⟨_,List.mem_of_getElem? he,h.matchGraph hc⟩
  contradiction

def checkAll {α : Type} (width : ℕ) (l : List α) (c : ℕ) (f : α → ℕ → Bool) : Bool :=
  l.zipIdx.all (fun p => f p.1 ((c >>> (width*p.2)) % 2^width))

theorem checkAll.sound {α : Type} {width c : ℕ} {l : List α} {f} {a}
    (h : checkAll width l c f) (ha : a ∈ l) : ∃ u, f a u = true := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ha
  exact ⟨_,List.all_eq_true.mp h (a,i) (List.mem_zipIdx_iff_getElem?.mpr hi)⟩

def advance (n : ℕ) (w : Weights N) (t : Counts) (L M : List Raw) (codes : List ℕ) : Bool :=
  L.zipIdx.all fun p =>
    checkAll 80 (t.options N) (codes[p.2]?.getD 0) fun m => step n t w M (m::p.1)

theorem SomeGraph.extend {codes} (ht : t.Valid w) (hx : advance n w t L M codes)
    (h : SomeGraph a w L (k+1)) : SomeGraph a w M k := by
  obtain ⟨E,hE,he⟩ := h
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hE
  obtain ⟨m,hm,hn⟩ := he.add ht
  obtain ⟨c,hc⟩ := checkAll.sound
    (List.all_eq_true.mp hx (E,i) (List.mem_zipIdx_iff_getElem?.mpr hi)) hm
  exact hn.step ht hc

end QuaternionComplexity.Shape
