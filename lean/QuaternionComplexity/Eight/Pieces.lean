import QuaternionComplexity.Eight.Partners

/-! Under the pairing obtained by multiplying by s, the two summands
of a pair on a tight slice are negative transposes. Thus the coefficient
of their sum in the alternating part of the s-slice is the sum of their
normalized coordinates along s. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset

variable {d : Decomp 8} {p q r s x y z : V} {A : S8} {e f g k : Duo} {a : ℚ}

def piece (d : Decomp 8) (s x y z : V) (t : I8) :=
  pairing (d.a t) x * pairing (d.b t) y * pairing (d.c t) (K s z)

def Duo.part (e : Duo) (d : Decomp 8) (s x y z : V) :=
  ∑ i ∈ e.ids, piece d s x y z i

theorem Duo.expand (e : Duo) (d : Decomp 8) (s x y z : V) :
    e.part d s x y z = piece d s x y z e.i + piece d s x y z e.j := by
  simp [part,ids,e.ne]

theorem Halves.parts (h : Halves d p q A) (l : Cover8 A e f) (m : Cover8 Aᶜ g k)
    (s x y z : V) :
    pairing (K x y) (K s z) = (e.part d s x y z + f.part d s x y z) +
      (g.part d s x y z + k.part d s x y z) := by
  have _ := h.first.card
  unfold Duo.part
  rw [← sum_union l.dis,← sum_union m.dis,← l.eq,← m.eq,sum_add_sum_compl]
  exact (d.tri x y _).symm

def Duo.trace (e : Duo) (d : Decomp 8) (p s : V) :=
  pairing (d.a e.i) s / pairing (d.a e.i) p + pairing (d.a e.j) s / pairing (d.a e.j) p

theorem piece_scale {i : I8} (hne : pairing (d.a i) p ≠ 0) (s y z : V) :
    piece d s s y z i =
      (pairing (d.a i) s / pairing (d.a i) p) * piece d s p y z i := by
  unfold piece
  rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ hne]

theorem Partners.transpose (h : Partners d s e) (t : Tight d p A) (sub : e.ids ⊆ A)
    (ps : pairing p s = 0) (y z : V) :
    piece d s p y z e.i = -piece d s p z y e.j := by
  obtain ⟨u,v,_,_,hi,hj⟩ := h.rel
  have he := t.balance sub ps hi hj
  unfold piece
  rw [hi,hj,pairing_smul_left,pairing_smul_left,paired_K,paired_K]
  linear_combination (pairing s s * pairing (d.b e.i) y * pairing (d.b e.j) z) * he

theorem Partners.alt (h : Partners d s e) (t : Tight d p A) (sub : e.ids ⊆ A)
    (ps : pairing p s = 0) (y z : V) :
    e.part d s s y z - e.part d s s z y = e.trace d p s * e.part d s p y z := by
  rw [Duo.expand,Duo.expand,Duo.expand,piece_scale (t.active (sub e.fst)).1,
    piece_scale (t.active (sub e.snd)).1,piece_scale (t.active (sub e.fst)).1,
    piece_scale (t.active (sub e.snd)).1,h.transpose t sub ps z y,h.transpose t sub ps y z,
    Duo.trace]
  ring

theorem Duo.scale_part (he : e.level d p x a) (s y z : V) :
    e.part d s x y z = a * e.part d s p y z := by
  unfold part
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [piece,piece,he i hi,mul_assoc,mul_assoc,mul_assoc]

theorem Duo.zero_part (he : pairing (d.b e.i) y = 0) (hf : pairing (d.b e.j) y = 0)
    (x s z : V) : e.part d s x y z = 0 := by
  rw [Duo.expand,piece,piece,he,hf]
  ring

theorem Halves.trace_eq (h : Halves d p q A) (fr : Quad p q r s)
    (l : Cover8 A e f) (m : Cover8 Aᶜ g k) (ep : Partners d s e)
    (fp : Partners d s f) (gp : Partners d s g) (kp : Partners d s k) (y z : V) :
    (e.trace d p s * e.part d s p y z + f.trace d p s * f.part d s p y z) +
    (g.trace d q s * g.part d s q y z + k.trace d q s * k.part d s q y z) = 0 := by
  have eq : pairing (K s y) (K s z) = pairing (K s z) (K s y) := pairing_comm _ _
  rw [h.parts l m,h.parts l m] at eq
  rw [← ep.alt h.first l.sub fr.ps,← fp.alt h.first l.swap.sub fr.ps,
    ← gp.alt h.second m.sub fr.qs,← kp.alt h.second m.swap.sub fr.qs]
  linear_combination eq

end QuaternionComplexity.H
