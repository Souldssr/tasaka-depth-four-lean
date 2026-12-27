import BrownClosed

/- The two fully symmetric summands of the annihilator. -/
namespace BrownThree
noncomputable section
variable {q s : Q3} {d : ℕ}

private theorem in_vertices (hs : Quad s) (st : ∀ x y z, s x y z = s y x z) :
    Total (unvertex s) := by
  have h := hs.unedge
  have t (x y z : ℚ) : unvertex s x y z =
      unedge s ((x+y)/2) ((x-y)/2) z := by
    unfold unvertex unedge
    congr 1 <;> ring
  constructor
  · constructor
    · intro x y z
      rw [t,t,show (-x+y)/2 = -((x-y)/2) by ring,show (-x-y)/2 = -((x+y)/2) by ring,
        h.fst,h.snd,h.exch]
    · intro x y z
      rw [t,t,show (x+ -y)/2=(x-y)/2 by ring,show (x- -y)/2=(x+y)/2 by ring,h.exch]
    · intro x y z
      rw [t,t,h.trd]
    · intro x y z
      rw [t,t,add_comm y x,show (y-x)/2 = -((x-y)/2) by ring,h.snd]
  · intro x y z
    unfold unvertex
    rw [st,add_comm y z]

private theorem in_edges (hq : Quad q) (hc : ∀ x y z, q x y z = q (y-x) y z) :
    Total (unedge q) := by
  refine ⟨hq.unedge,?_⟩
  intro x y z
  rw [← hq.unedge.snd x z y,← hq.unedge.trd x (-z) y]
  unfold unedge
  rw [hc]
  congr 1 <;> ring

theorem Quad.decompose (hq : Quad q) (hp : H (2*d) q) (hd : defect q = 0) :
    ∃ a b : Q3, H (2*d) a ∧ Total a ∧ H (2*d) b ∧ Total b ∧ q = vertex a + edge b := by
  obtain ⟨s,hs,hr,ht,hc⟩ := (hq.closed hd).integrate hp.corner
  have st (x y z : ℚ) : s x y z = s y x z := by
    rw [hr x y z,ht z y x,hr z x y]
  have pivot (x y z : ℚ) : s (y-x) y (y-z) = s x y z := by
    have a := hc (y-x) y z
    have b := hc z y (y-x)
    rw [sub_sub_cancel,hq.corner_r] at a
    rw [hr z y (y-x),hr (y-z) y (y-x),hq.corner_rev,hq.corner_r] at b
    linear_combination a - b
  have sq : Quad s := by
    refine ⟨hs.simultaneous,hr,?_⟩
    intro x y z
    rw [ht (y-x) (z-x) (-x),← hs.simultaneous (y-x) (-x) (z-x),
      neg_sub,neg_neg,neg_sub,pivot,st x y z]
  have ct (x y z : ℚ) : q x y z - s x y z = q (y-x) y z - s (y-x) y z := by
    have v := hc x y z
    unfold corner at v
    linear_combination -v
  refine ⟨unvertex s,BrownThree.unedge (fun x y z => q x y z - s x y z),hs.unvertex,
    in_vertices sq st,(hp.sub hs).unedge,in_edges (hq.sub sq) ct,?_⟩
  rw [vertex_unvertex,edge_unedge]
  funext x y z
  simp only [Pi.add_apply]
  ring

end
end BrownThree
