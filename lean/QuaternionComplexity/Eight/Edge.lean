import QuaternionComplexity.Eight.Reflection
import QuaternionComplexity.Eleven.Shape

/-! Apply reflection to actual wires. A link between two used wires
with third direction s fixes their normalized coordinate perpendicular
to s. No two different links of the same color share an endpoint. -/
noncomputable section
namespace QuaternionComplexity.H
open Finset

variable {d : Decomp 8} {B : Bank d 6} {u v w x y z p q r s : V} {A : S8}

namespace Bank
variable (B : Bank d 6)

theorem eight_nz (i) : d.a i ≠ 0 := by
  intro he
  have bad := left_cap d ![] {i} (by simp [he]; exact Inside.zero _)
  simp [required] at bad

theorem exact_repr (i) : ∃ c : ℚ, c ≠ 0 ∧ d.a i = c • B.wire i := by
  obtain ⟨c,hc⟩ := B.repr i
  exact ⟨c,fun he => eight_nz (d := d) i (by rw [hc,he,zero_smul]),hc⟩

theorem inj8 : Function.Injective B.wire := by
  apply Set.injOn_univ.mp
  rw [← coe_univ]
  apply card_image_iff.mp
  exact card_image_le.antisymm (by simpa [used] using B.eight_used rfl)

theorem two_only (hu : u ∈ B.used) (hv : v ∈ B.used) (hw : w ∈ B.used)
    (ne : u ≠ v) (he : Two u v w) : w = u ∨ w = v := by
  by_contra! h
  have hc := B.cap ![u,v] {u,v,w} (by
    simp
    exact ⟨Inside.elem _ 0,Inside.elem _ 1,he⟩)
  simp only [required,sum_insert (show u ∉ ({v,w} : Finset V) by simp [ne,h.1.symm]),
    sum_insert (show v ∉ ({w} : Finset V) by simp [h.2.symm]),sum_singleton] at hc
  have := (B.pos _).mpr hu
  have := (B.pos _).mpr hv
  have := (B.pos _).mpr hw
  omega

end Bank

structure Edge8 (B : Bank d 6) (p s x y : V) : Prop where
  used : x ∈ B.used
  used' : y ∈ B.used
  xp : pairing x p ≠ 0
  yp : pairing y p ≠ 0
  ne : x ≠ y
  mix : Mix x y s

def Reflected (p s x y : V) :=
  pairing x s / pairing x p + pairing y s / pairing y p = 0

namespace Edge8

theorem swap (h : Edge8 B p s x y) : Edge8 B p s y x :=
  ⟨h.used',h.used,h.yp,h.xp,h.ne.symm,h.mix.swap⟩

theorem unique (h : Edge8 B p s x y) (h' : Edge8 B p s x z) : z = y :=
  (B.two_only h.used h.used' h'.used' h.ne
    (h'.mix.swap.flip.closed (h.mix.closed (Inside.elem _ 0) (Inside.elem _ 1))
      (Inside.elem _ 0))).resolve_left h'.ne.symm

theorem apart (h : Edge8 B p s x y) (h' : Edge8 B p s z w) (hx : z ≠ x) (hy : z ≠ y) :
    w ≠ x ∧ w ≠ y := by
  constructor
  · rintro rfl; exact hy (h.unique h'.swap)
  rintro rfl; exact hx (h.swap.unique h'.swap)

theorem trace (h : Edge8 B p s x y) (ht : Tight d p A) (hr : pairing s r = 0)
    (hp : pairing s p = 0) :
    ∃ e : Duo, e.ids ⊆ A ∧ B.wire e.i = x ∧ B.wire e.j = y ∧
      e.level d p r (pairing x r / pairing x p) ∧
      (e.trace d p s = 0 → Reflected p s x y) := by
  obtain ⟨i,_,hi⟩ := mem_image.mp h.used
  obtain ⟨j,_,hj⟩ := mem_image.mp h.used'
  obtain ⟨a,ha,ei⟩ := B.exact_repr i
  obtain ⟨b,hb,ej⟩ := B.exact_repr j
  rw [hi] at ei
  rw [hj] at ej
  refine ⟨⟨i,j,fun e => h.ne (hi.symm.trans (by rw [e,hj]))⟩,?_,hi,hj,?_,?_⟩
  · simp only [Duo.ids,insert_subset_iff,singleton_subset_iff,ht.mem,ei,ej,pairing_smul_left]
    exact ⟨mul_ne_zero ha h.xp,mul_ne_zero hb h.yp⟩
  · let t := pairing x r / pairing x p
    have hx : pairing x (r - t • p) = 0 := by
      rw [pairing_sub_right,pairing_smul_right,div_mul_cancel₀ _ h.xp,sub_self]
    have hy := h.mix.swap.left (x := r - t • p)
      (by rw [pairing_sub_right,pairing_smul_right,hr,hp,mul_zero,sub_zero]) hx
    intro k hk
    apply sub_eq_zero.mp
    rw [← pairing_smul_right,← pairing_sub_right]
    change k ∈ ({i,j} : S8) at hk
    rcases mem_insert.mp hk with rfl|h'
    · rw [ei,pairing_smul_left,hx,mul_zero]
    rw [mem_singleton.mp h',ej,pairing_smul_left,hy,mul_zero]
  simp only [Duo.trace,Reflected,ei,ej,pairing_smul_left,mul_div_mul_left _ _ ha,
    mul_div_mul_left _ _ hb,imp_self]

theorem nonorthogonal (h : Edge8 B p s x y) (hs : s ≠ 0)
    (hr : Reflected p s x y) : pairing x s ≠ 0 := by
  intro he
  rw [Reflected,he,zero_div,zero_add,div_eq_zero_iff] at hr
  exact pairing_self_ne hs (h.mix.pair he (hr.resolve_right h.yp))

end Edge8
end QuaternionComplexity.H
