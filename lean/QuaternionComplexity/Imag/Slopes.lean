import QuaternionComplexity.Imag.Fan

/-! The two surviving support patterns share a three-by-three minor.
Its diagonal has a common value. The off-diagonal entries have
opposite signs and each is supplied by just one term. -/
namespace QuaternionComplexity.Imag

abbrev Row := Fin 7 → ℚ

variable {m g : ℕ} {i j k : Fin m}
variable {x y z u v w : Row} {C : Fin 7 → Vec m ℚ}

def entrySum (C : Fin 7 → Vec m ℚ) (x u : Row) : Vec m ℚ :=
  fun l => ∑ t, x t * u t * C t l

def Pattern (p q : Fin 7) (x y z : Row) :=
  (x 1 = 0 ∧ x 2 = 0 ∧ x 4 = 0 ∧ x p = 0) ∧
  (y 0 = 0 ∧ y 2 = 0 ∧ y 3 = 0 ∧ y q = 0) ∧
  (z 0 = 0 ∧ z 1 = 0 ∧ z 5 = 0 ∧ z 6 = 0)

theorem diag_terms (h : Pattern 6 5 x y z) (r : Pattern 5 6 u v w)
    (l : Fin m) (C : Fin 7 → Vec m ℚ) :
    entrySum C x u l = x 0*u 0*C 0 l + x 3*u 3*C 3 l ∧
    entrySum C y v l = y 1*v 1*C 1 l + y 4*v 4*C 4 l ∧
    entrySum C z w l = z 2*w 2*C 2 l + (z 3*w 3*C 3 l + z 4*w 4*C 4 l) ∧
    entrySum C x w l = x 3*w 3*C 3 l ∧
    entrySum C z u l = z 3*u 3*C 3 l ∧
    entrySum C y w l = y 4*w 4*C 4 l ∧
    entrySum C z v l = z 4*v 4*C 4 l := by
  obtain ⟨⟨a,b,c,d⟩,⟨e,f,h,i⟩,⟨j,k,l',m⟩⟩ := h
  obtain ⟨⟨n,o,p,q⟩,⟨r,s,t,v'⟩,⟨w',a',b',c'⟩⟩ := r
  have univ7 : (Finset.univ : Finset (Fin 7)) = {0,1,2,3,4,5,6} := by decide
  simp [entrySum,univ7,a,b,c,d,e,f,h,i,j,k,l',m,n,o,p,q,r,s,t,v',w',a',b',c']

def Diagram (i j k : Fin m) (A B D F H G I : Vec m ℚ) :=
  (A i = 0 ∧ A j = 0 ∧ A k = 1) ∧
  (B i = 0 ∧ B j = 0 ∧ B k = 1) ∧
  (D i = 0 ∧ D j = 0 ∧ D k = 1) ∧
  (F i * H i < 0 ∧ F j = 0 ∧ F k = 0) ∧
  (G j * I j < 0 ∧ G i = 0 ∧ G k = 0)

theorem diagram_fan (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (h : Pattern 6 5 x y z) (r : Pattern 5 6 u v w)
    (d : Diagram i j k (entrySum C x u) (entrySum C y v) (entrySum C z w)
      (entrySum C x w) (entrySum C z u) (entrySum C y w) (entrySum C z v)) :
    Fan i j k ((x 0*u 0) • C 0) ((y 1*v 1) • C 1) ((z 2*w 2) • C 2) := by
  obtain ⟨⟨ai,aj,ak⟩,⟨bi,bj,bk⟩,⟨di,dj,dk⟩,⟨fi,fj,fk⟩,⟨gj,gi,gk⟩⟩ := d
  obtain ⟨a,b,c,d,e,f,g⟩ := diag_terms h r i C
  rw [a] at ai
  rw [b] at bi
  rw [c] at di
  rw [d,e] at fi
  rw [f] at gi
  obtain ⟨a,b,c,d,e,f,g⟩ := diag_terms h r j C
  rw [a] at aj
  rw [b] at bj
  rw [c] at dj
  rw [d] at fj
  rw [f,g] at gj
  obtain ⟨a,b,c,d,e,f,g⟩ := diag_terms h r k C
  rw [a] at ak
  rw [b] at bk
  rw [c] at dk
  rw [d] at fk
  rw [f] at gk
  have nx : x 3 * w 3 ≠ 0 := fun he => fi.ne (by rw [he,zero_mul,zero_mul])
  have ny : y 4 * w 4 ≠ 0 := fun he => gj.ne (by rw [he,zero_mul,zero_mul])
  have z₁ := (mul_eq_zero.mp fj).resolve_left nx
  have z₂ := (mul_eq_zero.mp fk).resolve_left nx
  have z₃ := (mul_eq_zero.mp gi).resolve_left ny
  have z₄ := (mul_eq_zero.mp gk).resolve_left ny
  simp only [z₁,z₂,z₃,z₄,mul_zero,add_zero] at aj ak bi bk di dj dk
  refine ⟨ij,ik,jk,ak,bk,dk,aj,bi,?_,?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul]
    rw [eq_neg_of_add_eq_zero_left ai,eq_neg_of_add_eq_zero_left di,neg_mul_neg]
    convert fi using 1
    ring
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [eq_neg_of_add_eq_zero_left bj,eq_neg_of_add_eq_zero_left dj,neg_mul_neg]
  convert gj using 1
  ring

theorem diagram_impossible (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (h : Pattern 6 5 x y z) (r : Pattern 5 6 u v w)
    (d : Diagram i j k (entrySum C x u) (entrySum C y v) (entrySum C z w)
      (entrySum C x w) (entrySum C z u) (entrySum C y w) (entrySum C z v))
    (s : Supply C g) (hg : g ≤ 3) : False := by
  obtain ⟨S,p,ready⟩ := s
  have hf := diagram_fan ij ik jk h r d
  have need {a : ℚ} {t} (ha : (a • C t) k = 1) : Obtains S (a • C t) :=
    Obtains.of_scale (ready t) (fun e => one_ne_zero (ha.symm.trans (congrFun e k))) ⟨_,rfl⟩
  exact hf.lower p hg (need hf.xk) (need hf.yk) (need hf.zk)

end QuaternionComplexity.Imag
