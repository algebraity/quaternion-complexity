import QuaternionComplexity.Rot.Planes

/-! At most ten gates leave at most one gate other than the nine
required outputs. Products cannot introduce new affine directions. -/
noncomputable section
namespace QuaternionComplexity.Rot
open Finset
open scoped Classical

variable {S : Set Wire} {G P : Finset Wire} {f g : Wire} {i : Fin 9}

theorem source.affine (h : source f) : IsAffineForm f := by
  rcases h with ⟨j,rfl⟩|rfl
  · exact ⟨0,axis j,by simp⟩
  exact ⟨1,0,by simp⟩

theorem gate (h : History S G P) (hf : f ∈ S) (t : Target f i) : f ∈ G := by
  exact h.induct (fun w => Target w i → w ∈ G)
    (fun _ hs a => False.elim (a.no_affine hs.affine))
    (fun _ _ _ _ _ _ hg _ _ _ => hg)
    (fun _ _ _ _ ha hb _ _ _ a => False.elim (a.no_mul ha hb)) _ hf t

def Assigned (G : Finset Wire) (w : Wire) :=
  ∀ f ∈ G, (∃ i, Target f i) ∨ f = w

theorem spare (h : History S G P) (o : Outputs S) (hg : G.card ≤ 10) :
    ∃ w, Assigned G w ∧ (G.card ≤ 9 → w = 0) := by
  choose u hu t using o
  have inj : Function.Injective u := by
    intro i j he
    exact (t i).unique (by rw [he];exact t j)
  let A := univ.image u
  have card : A.card = 9 := by simp [A,card_image_of_injective _ inj]
  have sub : A ⊆ G := by
    intro f hf
    obtain ⟨i,_,rfl⟩ := mem_image.mp hf
    exact gate h (hu i) (t i)
  have all {f} (ha : f ∈ A) : ∃ i, Target f i := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact ⟨_,t i⟩
  by_cases he : G.card ≤ 9
  · have eq := eq_of_subset_of_card_le sub (by omega)
    exact ⟨0,fun f hf => .inl (all (by rwa [eq])),fun _ => rfl⟩
  have one : (G \ A).card = 1 := by rw [card_sdiff_of_subset sub]; omega
  obtain ⟨w,hw⟩ := card_eq_one.mp one
  refine ⟨w,?_,fun h => False.elim (he h)⟩
  intro f hf
  by_cases ha : f ∈ A
  · exact .inl (all ha)
  exact .inr (mem_singleton.mp (hw ▸ mem_sdiff.mpr ⟨hf,ha⟩))

theorem affine_const {a b : V} (h : ∀ x, pairing a x * pairing b x = 0) :
    (∀ x, pairing a x = 0) ∨ (∀ x, pairing b x = 0) := by
  by_contra! e
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := e
  have u := (mul_eq_zero.mp (h x)).resolve_left hx
  have v := (mul_eq_zero.mp (h y)).resolve_right hy
  exact mul_ne_zero hx hy (by simpa [pairing_add_right,u,v] using h (x+y))

theorem affine_mul (hf : IsAffineForm f) (hg : IsAffineForm g)
    (hp : IsAffineForm (f*g)) :
    (∃ c : ℚ, f*g = c • f) ∨ (∃ c : ℚ, f*g = c • g) := by
  obtain ⟨a,u,hu⟩ := hf
  obtain ⟨b,v,hv⟩ := hg
  obtain ⟨c,w,hw⟩ := hp
  have he : c = a*b := by simpa [hu,hv] using (hw 0).symm
  have eq (x) := (even_mul hu hv x).symm.trans (even_affine hw x)
  simp only [he,add_eq_left] at eq
  rcases affine_const eq with h|h
  · exact .inr ⟨a,by funext x;simp [hu,h]⟩
  exact .inl ⟨b,by funext x;simp [hv,h,mul_comm]⟩

def AffineOrigin (w f : Wire) :=
  (∃ c, f = fun _ => c) ∨ (∃ i, ∃ c : ℚ, f = fun x => c * x i) ∨
    (IsAffineForm w ∧ ∃ c : ℚ, f = c • w)

theorem AffineOrigin.scale {w} (h : AffineOrigin w f) (a : ℚ) : AffineOrigin w (a • f) := by
  rcases h with ⟨c,rfl⟩|⟨i,c,rfl⟩|⟨hw,b,rfl⟩
  · exact .inl ⟨a*c,rfl⟩
  · exact .inr (.inl ⟨i,a*c,funext fun x => (mul_assoc a c (x i)).symm⟩)
  exact .inr (.inr ⟨hw,a*b,(mul_smul ..).symm⟩)

theorem origin {w} (h : History S G P) (a : Assigned G w)
    (hf : f ∈ S) (ha : IsAffineForm f) : AffineOrigin w f := by
  refine h.induct (fun f => IsAffineForm f → AffineOrigin w f) ?_ ?_ ?_ f hf ha
  · rintro f (⟨i,rfl⟩|rfl) _
    · exact .inr (.inl ⟨i,1,by simp⟩)
    exact .inl ⟨1,rfl⟩
  · intro b c u v _ _ hg _ _ ha
    rcases a _ hg with ⟨i,t⟩|he
    · exact (t.no_affine ha).elim
    rw [he] at ha ⊢
    exact .inr (.inr ⟨ha,1,(one_smul ..).symm⟩)
  intro u v _ _ hu hv _ ih jh h
  rcases affine_mul hu hv h with ⟨c,e⟩|⟨c,e⟩
  · rw [e]; exact (ih hu).scale c
  rw [e];exact (jh hv).scale c

end QuaternionComplexity.Rot
