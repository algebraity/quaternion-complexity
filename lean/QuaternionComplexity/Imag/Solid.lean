import QuaternionComplexity.Imag.Extraction

/-! A wire made in two gates is supported on at most two coordinates,
or all its nonzero coefficients are signed dyadic powers. Thus a wire
that remains mixed modulo three cannot have lost a coordinate. -/
namespace QuaternionComplexity.Imag

variable {m g : ℕ} {S : Set (Vec m ℚ)} {x y : Vec m ℚ} {u : Vec m K}

def Narrow (x : Vec m ℚ) := ∃ i j, ∀ k, k ≠ i → k ≠ j → x k = 0
def Simple (x : Vec m ℚ) := ∀ i, x i = 0 ∨ Scale (x i)
def Mixed (v : Vec m K) := ∃ i j, i ≠ j ∧ v i ≠ 0 ∧ v j ≠ 0

theorem Narrow.scale (h : Narrow x) (a : ℚ) : Narrow (a • x) := by
  obtain ⟨i,j,h⟩ := h
  exact ⟨i,j,fun k ki kj => by simp [h _ ki kj]⟩

theorem Simple.scale {a : ℚ} (h : Simple x) (ha : Scale a) : Simple (a • x) := by
  intro i
  rcases h i with e|hi
  · exact .inl (by simp [e])
  exact .inr (ha.mul hi)

def Atom (x : Vec m ℚ) := ∃ i, ∃ a : ℚ, Scale a ∧ x = a • basis i

theorem atom_of_ready (hx : Ready (Set.range basis) x) : Atom x := by
  obtain ⟨a,ha,_,⟨i,rfl⟩,e⟩ := hx
  exact ⟨i,a,ha,e⟩

theorem Atom.narrow (h : Atom x) : Narrow x := by
  obtain ⟨i,a,_,rfl⟩ := h
  exact ⟨i,i,by intro k ki _;simp [basis,ki.symm]⟩

theorem Atom.join (h : Atom x) (k : Atom y) : Narrow (x+y) := by
  obtain ⟨i,a,_,rfl⟩ := h
  obtain ⟨j,b,_,rfl⟩ := k
  exact ⟨i,j,by intro t ti tj;simp [basis,Ne.symm ti,Ne.symm tj]⟩

theorem Atom.third {z : Vec m ℚ} (a : Atom x) (b : Atom y) (c : Atom z)
    {r : ℚ} (hr : Scale r) : Narrow (r • (x+y)+z) ∨ Simple (r • (x+y)+z) := by
  obtain ⟨i,x,hx,rfl⟩ := a
  obtain ⟨j,y,hy,rfl⟩ := b
  obtain ⟨k,z,hz,rfl⟩ := c
  by_cases ij : i = j
  · subst j
    exact .inl ⟨i,k,by intro t ti tk;simp [basis,Ne.symm ti,Ne.symm tk]⟩
  by_cases ik : i = k
  · subst k
    exact .inl ⟨i,j,by intro t ti tj;simp [basis,Ne.symm ti,Ne.symm tj]⟩
  by_cases jk : j = k
  · subst k
    exact .inl ⟨i,j,by intro t ti tj;simp [basis,Ne.symm ti,Ne.symm tj]⟩
  right
  intro t
  by_cases ti : t = i
  · subst t;right;simpa [basis,Ne.symm ij,Ne.symm ik] using hr.mul hx
  by_cases tj : t = j
  · subst t;right;simpa [basis,ij,Ne.symm jk] using hr.mul hy
  by_cases tk : t = k
  · subst t;right;simpa [basis,ik,jk] using hz
  exact .inl (by simp [basis,Ne.symm ti,Ne.symm tj,Ne.symm tk])

theorem gate_two (hg : g ≤ 2) (p : Pool g S) (h : Ready S x) :
    Narrow x ∨ Simple x := by
  induction p generalizing x with
  | start => exact .inl (atom_of_ready h).narrow
  | @gate n B a b hp ha hb ih =>
    obtain ⟨r,hr,v₀,hv₀,rfl⟩ := h
    rcases Set.mem_insert_iff.mp hv₀ with rfl|hv₀
    · suffices Narrow (a+b) ∨ Simple (a+b) from
        this.imp (fun h => h.scale _) (fun h => h.scale hr)
      cases hp with
      | start => exact .inl ((atom_of_ready ha).join (atom_of_ready hb))
      | @gate k U y z p hy hz =>
        have e : k = 0 := by omega
        subst k
        cases p
        have ey := atom_of_ready hy
        have ez := atom_of_ready hz
        obtain ⟨s,hs,u,hu,rfl⟩ := ha
        obtain ⟨t,ht,v,hv,rfl⟩ := hb
        rcases Set.mem_insert_iff.mp hu with rfl|hu <;> rcases Set.mem_insert_iff.mp hv with rfl|hv
        · rw [← add_smul];exact .inl ((ey.join ez).scale _)
        · exact ey.third ez (atom_of_ready ⟨_,ht,_,hv,rfl⟩) hs
        · rw [add_comm];exact ey.third ez (atom_of_ready ⟨_,hs,_,hu,rfl⟩) ht
        exact .inl ((atom_of_ready ⟨_,hs,_,hu,rfl⟩).join (atom_of_ready ⟨_,ht,_,hv,rfl⟩))
    exact ih (by omega) ⟨r,hr,v₀,hv₀,rfl⟩

theorem solid_mixed (hg : g ≤ 2) (p : Pool g S) (h : Ready S x) (r : Reduce x u)
    (mix : Mixed u) (k) (hk : u k = 0) : x k = 0 := by
  rcases gate_two hg p h with ⟨a,b,off⟩|simple
  · obtain ⟨i,j,ij,hi,hj⟩ := mix
    have mem (t) (ht : u t ≠ 0) : t = a ∨ t = b := by
      by_contra! ne
      exact (r t).ne ht (off _ ne.1 ne.2)
    have := mem i hi
    have := mem j hj
    apply off <;> grind
  rcases simple k with e|hs
  · exact e
  obtain ⟨v,hv,hv'⟩ := Mod3.scale hs
  exact False.elim (hv ((hv'.unique (r k)).trans hk))

end QuaternionComplexity.Imag
