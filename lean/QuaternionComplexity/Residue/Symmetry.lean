import QuaternionComplexity.Residue.Sound
import QuaternionComplexity.Residue.Moves

namespace QuaternionComplexity.R3
open Imag

def Duo.move (d : Duo) (i : Fin 4) : Duo := ⟨d.a.move i,d.b.move i⟩

variable {s : Scope} {z : Spot} {d e : Duo} {x y u v : W} {xs : List W}

theorem Good.move (h : Good s xs d) (i) :
    Good (s.move i) (xs.map (turn i)) (d.move i) := by
  refine ⟨h.a.move i,h.b.move i,?_,?_,?_⟩
  · intro w hw
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
    exact (h.left _ ha).move i
  · intro w hw
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
    exact (h.right _ ha).move i
  intro w hw
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
  exact (h.sep _ ha).move i

theorem Good.reorder (h : Good s xs d) {ys : List W} (k : ∀ w ∈ ys, w ∈ xs) : Good s ys d :=
  ⟨h.a,h.b,fun w hw => h.left w (k w hw),fun w hw => h.right w (k w hw),
    fun w hw => h.sep w (k w hw)⟩

theorem Good.swap (h : Good s [x,y] d) : Good s [y,x] d :=
  h.reorder (by simp [or_comm])

theorem Good.swap12 (h : Good s [x,y,u] d) : Good s [y,x,u] d :=
  h.reorder (by simp [or_comm,or_left_comm])

theorem Good.swap23 (h : Good s [x,y,u] d) : Good s [x,u,y] d :=
  h.reorder (by simp [or_comm])

theorem Cross.move (h : Cross x d e) (i) : Cross (turn i x) (d.move i) (e.move i) :=
  ⟨h.aa.move i,h.ab.move i,h.ba.move i,h.bb.move i⟩

theorem Cross.difference (h : Cross (x-y) d e) (i) :
    Cross (turn i x - turn i y) (d.move i) (e.move i) := turn_sub i x y ▸ h.move i

theorem Wing.move (h : Wing s z x y) (i) : Wing (s.move i) (z.move i) (turn i x) (turn i y) := by
  obtain ⟨p,a,b,hp,ha,hb,pa,pb,ab⟩ := h
  refine ⟨p.move i,a.move i,b.move i,hp.move i,?_,?_,pa.move i,pb.move i,ab.difference i⟩
  · simpa only [List.map_cons,List.map_nil,turn_sub] using ha.move i
  simpa only [List.map_cons,List.map_nil,turn_sub] using hb.move i

theorem Wing.swap (h : Wing s z x y) : Wing s z y x := by
  obtain ⟨p,a,b,hp,ha,hb,pa,pb,ab⟩ := h
  exact ⟨p,b,a,hp.swap,hb,ha,pb,pa,ab.rev⟩

theorem Twin.move (h : Twin x y u v) (i) : Twin (turn i x) (turn i y) (turn i u) (turn i v) := by
  obtain ⟨s,z,t,a,b⟩ := h
  exact ⟨_,_,t.move i,a.move i,b.move i⟩

theorem Twin.swap (h : Twin x y u v) : Twin y x u v := by
  obtain ⟨s,z,t,a,b⟩ := h
  exact ⟨_,_,t,a.swap,b⟩

theorem Twin.change (h : Twin x y u v) : Twin u v x y := by
  obtain ⟨s,z,t,a,b⟩ := h
  exact ⟨_,_,t,b,a⟩

theorem Star.move (h : Star x y u) (i) : Star (turn i x) (turn i y) (turn i u) := by
  obtain ⟨s,d,a,b,c,m,hd,ha,hb,hc,da,db,dc,ab,ac,bc⟩ := h
  refine ⟨_,_,_,_,_,m.move i,hd.move i,?_,?_,?_,da.move i,db.move i,dc.move i,
    ab.difference i,ac.difference i,bc.difference i⟩
  · simpa only [List.map_cons,List.map_nil,turn_sub] using ha.move i
  · simpa only [List.map_cons,List.map_nil,turn_sub] using hb.move i
  simpa only [List.map_cons,List.map_nil,turn_sub] using hc.move i

theorem Star.swap (h : Star x y u) : Star y x u := by
  obtain ⟨s,d,a,b,c,m,hd,ha,hb,hc,da,db,dc,ab,ac,bc⟩ := h
  exact ⟨_,d,b,a,c,m,hd.swap12,hb,ha,hc.swap23,db,da,dc,ab.rev,bc,ac⟩

theorem Star.flip (h : Star x y u) : Star x u y := by
  obtain ⟨s,d,a,b,c,m,hd,ha,hb,hc,da,db,dc,ab,ac,bc⟩ := h
  exact ⟨_,d,a,c,b,m,hd.swap23,ha.swap23,hc,hb,da,dc,db,ac,ab,bc.rev⟩

end QuaternionComplexity.R3
