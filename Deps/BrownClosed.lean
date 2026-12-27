import BrownQuad

/- The dihedral identities converting the annihilator condition to
   the two commuting finite differences. -/
namespace BrownThree
noncomputable section
variable {q : Q3}

def cycQ (q : Q3) : Q3 := fun x y z =>
  q x y z - q x z y + (q x (z-y) (-y) - q x (-y) (z-y)) +
    (q x (-z) (y-z) - q x (y-z) (-z))

def defect (q : Q3) : Q3 := fun x y z => cycQ q x y z + cycQ q (-x) y z

def hookQ (q : Q3) : Q3 := fun x y z =>
  corner q x y z - corner q x z y + corner q x (z-y) (-y)

theorem Quad.bend (hq : Quad q) (x y z : ℚ) :
    q (y-x) y z = q (-x) (-y) (z-y) := by
  rw [show z-y=-(y-z) by ring,hq.neg,← hq.pivot x y (y-z),sub_sub_cancel]

theorem Quad.defect_eq (hq : Quad q) (x y z : ℚ) :
    BrownThree.defect q x y z = hookQ q x y z + hookQ q (-x) y z := by
  unfold BrownThree.defect cycQ hookQ corner
  simp only [hq.bend x y z,hq.bend x z y,hq.bend x (z-y) (-y),hq.bend (-x) y z,
    hq.bend (-x) z y,hq.bend (-x) (z-y) (-y),neg_neg,neg_sub,
    show -y-(z-y) = -z by ring]
  ring

theorem Quad.corner_rev (hq : Quad q) (x y z : ℚ) :
    corner q x y z = corner q z y x := by
  unfold corner
  rw [hq.rev x,hq.rev (y-x),← hq.pivot z y (y-x),sub_sub_cancel]

theorem Quad.triangle (hq : Quad q) (x y z : ℚ) :
    corner q x (z-y) (-y) = corner q z (x+y) y + corner q y (z-x) (-x) := by
  have a : q x (z-y) (-y) = q z (x+y) y := by
    rw [hq.rev,hq.rot]
    congr 1 <;> ring
  have b : q (z-y-x) (z-y) (-y) = q (z-x-y) (z-x) (-x) := by
    rw [hq.rot,hq.rev,← hq.neg (z-x-y) (z-x) (-x)]
    congr 1 <;> ring
  have c : q (x+y-z) (x+y) y = q y (z-x) (-x) := by
    rw [hq.rev,hq.rot,hq.rev,← hq.neg y (z-x) (-x)]
    congr 1 <;> ring
  unfold corner
  rw [a,b,c]
  ring

private theorem row (hq : Quad q) (x y z : ℚ) :
    step (corner q) x y z - step (corner q) (x+z) y z -
    (step (corner q) x z y - step (corner q) (x+y) z y) = -defect q x y z := by
  have a (u v : ℚ) : corner q (x+u) u v = -corner q (-x) u v := by
    rw [show x+u = u- -x by ring,hq.corner_r]
  have b (u : ℚ) : corner q u (y-z) (-z) = -corner q (-u) (z-y) (-y) := by
    rw [← hq.corner_n u (y-z) (-z),neg_sub,neg_neg]
    simpa only [show z-y- -y=z by ring] using hq.corner_s (-u) (z-y) (-y)
  have c : corner q (x+z) (z-y) (-y) = corner q (x+y) (y-z) (-z) := by
    rw [b,show x+z = z-y- -(x+y) by ring,hq.corner_r]
  rw [hq.defect_eq]
  unfold step hookQ
  rw [a z y,a y z,c,b x]
  ring

private theorem col (hq : Quad q) (x y z : ℚ) :
    step (corner q) x y z - step (corner q) x y (z+y) -
    (step (corner q) z y x - step (corner q) z y (x+y)) = -defect q y x z := by
  have t := hq.triangle x (-y) z
  simp only [sub_neg_eq_add,neg_neg,← sub_eq_add_neg] at t
  rw [hq.defect_eq]
  unfold step hookQ
  rw [add_sub_cancel_right,add_sub_cancel_right,hq.corner_rev x z y,
    hq.corner_rev x z (-y),hq.corner_rev z x y,hq.corner_rev z x (-y),
    hq.triangle x y z,t]
  ring

theorem Quad.closed (hq : Quad q) (e : defect q = 0) : Closed (corner q) := by
  refine ⟨hq.corner_r,hq.corner_s,hq.corner_n,?_,?_⟩
  · intro x y z
    apply sub_eq_zero.mp
    simpa only [e,Pi.zero_apply,neg_zero] using row hq x y z
  · intro x y z
    apply sub_eq_zero.mp
    simpa only [e,Pi.zero_apply,neg_zero] using col hq x y z

end
end BrownThree
