import QuaternionComplexity.Eight.Twist

/-! When the left factors are covered by two perpendicular hyperplanes,
each slice gives a basis. A normal as a factor would force commutation
on one matrix entry, contradicting anticommutation there. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset

abbrev I8 := Fin 8
abbrev S8 := Finset I8
variable {d : Decomp 8} {p q r s x y u : V} {A B : S8} {t : I8}

theorem tight8 (hx : x ≠ 0) (ha : A.card ≤ 4)
    (ho : ∀ i ∉ A, pairing (d.a i) x = 0) : Tight d x A := by
  have h := slice_cap d x hx Aᶜ (fun i hi => ho i (mem_compl.mp hi))
  rw [card_compl,Fintype.card_fin] at h
  exact ⟨hx,by omega,ho⟩

structure Halves (d : Decomp 8) (p q : V) (A : S8) : Prop where
  first : Tight d p A
  second : Tight d q Aᶜ
  perp : pairing p q = 0

theorem halves (hp : p ≠ 0) (hq : q ≠ 0) (pq : pairing p q = 0)
    (h : ∀ i, pairing (d.a i) p = 0 ∨ pairing (d.a i) q = 0) :
    ∃ A, Halves d p q A := by
  let A := univ.filter fun i => pairing (d.a i) q = 0
  have hq' : ∀ i ∈ A, pairing (d.a i) q = 0 := fun _ hi => (mem_filter.mp hi).2
  have hc := slice_cap d q hq A hq'
  have ht : Tight d p A := tight8 hp (by omega) (fun i hi => (h i).resolve_right
    (fun he => hi (mem_filter.mpr ⟨mem_univ _,he⟩)))
  exact ⟨A,ht,tight8 hq (by rw [card_compl,Fintype.card_fin,ht.card]) (by simpa),pq⟩

theorem Halves.swap (h : Halves d p q A) : Halves d q p Aᶜ :=
  ⟨h.second,by simpa using h.first,flip h.perp⟩

theorem Tight.mem {n} {d : Decomp n} {A} {x} {i}
    (h : Tight d x A) : i ∈ A ↔ pairing (d.a i) x ≠ 0 :=
  ⟨fun hi => (h.active hi).1,fun he => by_contra fun hi => he (h.off i hi)⟩

theorem Tight.entry (h : Tight d q B) (ht : t ∈ B)
    (hoff : ∀ i ∉ B, pairing (d.a i) x * pairing (d.b i) y = 0) :
    pairing (d.b t) (K (K x y) q) =
      pairing (d.a t) x * pairing (d.b t) y * pairing (K (d.b t) (d.c t)) q := by
  rw [pairing_comm,cyclic,pairing_comm,← d.tri,sum_eq_single t]
  · rw [pairing_comm (d.c t),cyclic]
  · intro i _ hi
    by_cases hb : i ∈ B
    · rw [pairing_comm (d.c i),cyclic,h.orthogonal ht hb hi.symm,mul_zero]
    rw [hoff _ hb,zero_mul]
  simp

theorem Tight.commute (h : Tight d q B)
    (hr : ∀ i ∉ B, pairing (d.a i) r * pairing (d.b i) y = 0)
    (hs : ∀ i ∉ B, pairing (d.a i) s * pairing (d.b i) y = 0)
    (hr' : ∀ i ∉ B, pairing (d.a i) r * pairing (d.c i) u = 0)
    (hs' : ∀ i ∉ B, pairing (d.a i) s * pairing (d.c i) u = 0) :
    pairing (twist r q s y) u = pairing (twist s q r y) u := by
  rw [twist,twist,← d.tri,← d.tri]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ B
  · rw [h.entry hi hs,h.entry hi hr]
    ring
  rw [mul_right_comm,hr' i hi,mul_right_comm (pairing (d.a i) s),hs' i hi,zero_mul,zero_mul]

theorem Halves.no_normal (h : Halves d p q A) (ht : t ∈ A)
    (he : ∀ x, pairing p x = 0 → pairing (d.a t) x = 0) : False := by
  obtain ⟨s,hs,e⟩ := exists_perp ![p,q] (by decide)
  obtain ⟨r,f⟩ := Quad.complete h.first.ne h.second.ne hs h.perp (e 0) (e 1)
  obtain ⟨y,hy,off,eq⟩ := h.first.dual ht
  let u := K p (d.b t)
  have hu : pairing (K p y) u ≠ 0 := by
    unfold u
    rw [paired_K,pairing_comm y]
    apply mul_ne_zero (pairing_self_ne f.np)
    intro hh
    exact hy (cancel f.np (by rw [eq,hh,mul_zero,zero_smul]))
  have l (x) (hx : pairing p x = 0) (i) (hi : i ∉ Aᶜ) :
      pairing (d.a i) x * pairing (d.b i) y = 0 ∧
      pairing (d.a i) x * pairing (d.c i) u = 0 := by
    by_cases hit : i = t
    · rw [hit,he x hx,zero_mul,zero_mul]
      exact ⟨rfl,rfl⟩
    have hai : i ∈ A := by simpa using hi
    unfold u
    rw [off i hai hit,pairing_comm (d.c i),cyclic,h.first.orthogonal ht hai (Ne.symm hit),mul_zero]
    exact ⟨rfl,rfl⟩
  exact f.twist_nonzero hy hu (h.second.commute (fun i hi => (l r f.pr i hi).1)
    (fun i hi => (l s f.ps i hi).1) (fun i hi => (l r f.pr i hi).2)
    (fun i hi => (l s f.ps i hi).2))

end QuaternionComplexity.H
