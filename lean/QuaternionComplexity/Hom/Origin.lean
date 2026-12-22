import QuaternionComplexity.Hom.Program

/-! Every one of the nine output forms requires a separate gate.
For any selected subset of the targets we can inspect the first
gate reaching that subset, with both operands already available. -/
noncomputable section
namespace QuaternionComplexity.Hom
open Rot Finset
open scoped Classical

variable {S : Set Signal} {G P : Finset Signal} {u v w : Signal} {i j : Fin 9}

theorem Shows.lin (h : Shows u i) : u.1 = 0 := by
  rcases h with rfl|rfl <;> simp [goal]

theorem Shows.target (h : Shows u i) : Target u.2 i := by
  rcases h with rfl|rfl
  · exact ⟨1,one_ne_zero,by simp [goal]⟩
  exact ⟨-1,by decide,by simp [goal]⟩

theorem Shows.unique (h : Shows u i) (k : Shows u j) : i = j :=
  h.target.unique k.target

theorem Shows.no_times (h : Shows (times u v) i) : False :=
  (show Target ((pairing u.1) * (pairing v.1)) i from h.target).no_mul
    ⟨0,u.1,by simp⟩ ⟨0,v.1,by simp⟩

theorem Shows.no_input {k} (h : Shows (input k) i) : False := by
  have := congrFun h.lin k
  simp [input,axis] at this

theorem Run.split (h : Run S G P) (hw : w ∈ S) :
    (∃ i, w = input i) ∨ w ∈ G ∨ w ∈ P := by
  induction h with
  | start =>
    obtain ⟨i,rfl⟩ := hw
    exact .inl ⟨i,rfl⟩
  | gate _ _ _ _ _ ih | mul _ _ _ ih =>
    rcases Set.mem_insert_iff.mp hw with rfl|hw
    · simp
    simp only [mem_insert]
    specialize ih hw
    tauto

theorem Run.factor (h : Run S G P) (hw : w ∈ P) :
    ∃ u ∈ S, ∃ v ∈ S, w = times u v := by
  induction h with
  | start => simp at hw
  | gate _ _ _ _ _ ih =>
    obtain ⟨_,hu,_,hv,rfl⟩ := ih hw
    exact ⟨_,Set.mem_insert_of_mem _ hu,_,Set.mem_insert_of_mem _ hv,rfl⟩
  | mul _ hu hv ih =>
    rcases mem_insert.mp hw with rfl|hw
    · exact ⟨_,Set.mem_insert_of_mem _ hu,_,Set.mem_insert_of_mem _ hv,rfl⟩
    obtain ⟨_,hs,_,ht,rfl⟩ := ih hw
    exact ⟨_,Set.mem_insert_of_mem _ hs,_,Set.mem_insert_of_mem _ ht,rfl⟩

theorem Run.gates (h : Run S G P) : ∀ w ∈ G, w ∈ S := by
  induction h with
  | start => simp
  | mul _ _ _ ih => exact fun w hw => Set.mem_insert_of_mem _ (ih w hw)
  | gate _ _ _ _ _ ih =>
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact Set.mem_insert _ _
    exact Set.mem_insert_of_mem _ (ih _ hw)

theorem Run.output_gate (h : Run S G P) (hw : w ∈ S) (t : Shows w i) : w ∈ G := by
  rcases h.split hw with ⟨_,rfl⟩|hg|hp
  · exact t.no_input.elim
  · exact hg
  obtain ⟨_,_,_,_,rfl⟩ := h.factor hp
  exact t.no_times.elim

def Extra (u : Signal) := ¬∃ i, Shows u i
def extras (G : Finset Signal) := G.filter Extra

theorem Run.extra_count (h : Run S G P) (o : Outputs S) : (extras G).card + 9 ≤ G.card := by
  choose w hw ht using o
  have inj : Function.Injective w := by
    intro i j e
    exact (ht i).unique (by rw [e];exact ht j)
  let A := univ.image w
  have card : A.card = 9 := by simp [A,card_image_of_injective _ inj]
  have sub : A ⊆ G := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact h.output_gate (hw _) (ht i)
  have other : extras G ⊆ G \ A := by
    intro u hu
    obtain ⟨hg,he⟩ := mem_filter.mp hu
    refine mem_sdiff.mpr ⟨hg,?_⟩
    intro ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact he ⟨_,ht i⟩
  have le := card_le_card other
  rw [card_sdiff_of_subset sub] at le
  have := card_le_card sub
  omega

def Avoids (D : Finset (Fin 9)) (u : Signal) := ∀ i ∈ D, ¬Shows u i

theorem Run.first (h : Run S G P) (D : Finset (Fin 9)) (ex : ∃ w ∈ S, ¬Avoids D w) :
    ∃ u ∈ S, ∃ v ∈ S, ∃ a b : ℚ, Scale a ∧ Scale b ∧ Avoids D u ∧ Avoids D v ∧
      ¬Avoids D (a • u + b • v) := by
  induction h with
  | start =>
    obtain ⟨_,⟨_,rfl⟩,e⟩ := ex
    exact (e (fun _ _ t => t.no_input)).elim
  | @gate A G P x y a b _ hx hy ha hb ih =>
    by_cases e : ∃ w ∈ A, ¬Avoids D w
    · obtain ⟨_,hu,_,hv,t⟩ := ih e
      exact ⟨_,Set.mem_insert_of_mem _ hu,_,Set.mem_insert_of_mem _ hv,t⟩
    push Not at e
    obtain ⟨w,hw,ne⟩ := ex
    rcases Set.mem_insert_iff.mp hw with rfl|hw
    · exact ⟨_,Set.mem_insert_of_mem _ hx,_,Set.mem_insert_of_mem _ hy,
        a,b,ha,hb,e _ hx,e _ hy,ne⟩
    exact (ne (e _ hw)).elim
  | mul _ _ _ ih =>
    obtain ⟨w,hw,ne⟩ := ex
    rcases Set.mem_insert_iff.mp hw with rfl|hw
    · exact (ne (fun _ _ t => t.no_times)).elim
    obtain ⟨_,hu,_,hv,t⟩ := ih ⟨_,hw,ne⟩
    exact ⟨_,Set.mem_insert_of_mem _ hu,_,Set.mem_insert_of_mem _ hv,t⟩

end QuaternionComplexity.Hom
