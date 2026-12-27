import BrownIntegrate

/- Two copies of the signed permutation group. In the coordinates (a,b,c)
   of a quadrilateral with first vertex 0, one permutes vertices and one
   permutes the increments around the four sides. -/
namespace BrownThree
noncomputable section
variable {p q s : Q3} {d : ℕ}

structure Front (p : Q3) : Prop where
  fst : ∀ x y z, p (-x) y z = p x y z
  snd : ∀ x y z, p x (-y) z = p x y z
  trd : ∀ x y z, p x y (-z) = p x y z
  exch : ∀ x y z, p x y z = p y x z

structure Total (p : Q3) : Prop extends Front p where
  last : ∀ x y z, p x y z = p x z y

structure Quad (q : Q3) : Prop where
  neg : ∀ x y z, q (-x) (-y) (-z) = q x y z
  rev : ∀ x y z, q x y z = q z y x
  rot : ∀ x y z, q x y z = q (y-x) (z-x) (-x)

def edge (p : Q3) : Q3 := fun a b c => p b (a-c) (a-b+c)
def vertex (p : Q3) : Q3 := fun a b c => p (a+b-c) (-a+b+c) (a-b+c)
def unedge (q : Q3) : Q3 := fun x y z => q ((x+y+z)/2) x ((x-y+z)/2)
def unvertex (q : Q3) : Q3 := fun x y z => q ((x+z)/2) ((x+y)/2) ((y+z)/2)
def corner (q : Q3) : Q3 := fun x y z => q x y z - q (y-x) y z

theorem edge_unedge (q : Q3) : edge (unedge q) = q := by
  funext a b c
  unfold edge unedge
  congr 1 <;> ring

theorem vertex_unvertex (q : Q3) : vertex (unvertex q) = q := by
  funext a b c
  unfold vertex unvertex
  congr 1 <;> ring

theorem unedge_edge (q : Q3) : unedge (edge q) = q := by
  funext a b c
  unfold edge unedge
  dsimp only
  rw [show (a+b+c)/2 - (a-b+c)/2 = b by ring, show (a+b+c)/2-a+(a-b+c)/2 = c by ring]

theorem H.edge (hp : H d p) : H d (BrownThree.edge p) :=
  hp.comp H.yy (H.xx.sub H.zz) ((H.xx.sub H.yy).add H.zz)

theorem H.vertex (hp : H d p) : H d (BrownThree.vertex p) :=
  hp.comp ((H.xx.add H.yy).sub H.zz) ((H.xx.neg.add H.yy).add H.zz)
    ((H.xx.sub H.yy).add H.zz)

theorem H.half (hp : H d p) : H d (fun x y z => p x y z / 2) := by
  simpa only [div_eq_inv_mul] using hp.scale (2:ℚ)⁻¹

theorem H.unedge (hp : H d p) : H d (BrownThree.unedge p) :=
  hp.comp ((H.xx.add H.yy).add H.zz).half H.xx ((H.xx.sub H.yy).add H.zz).half

theorem H.unvertex (hp : H d p) : H d (BrownThree.unvertex p) :=
  hp.comp (H.xx.add H.zz).half (H.xx.add H.yy).half (H.yy.add H.zz).half

theorem H.corner (hp : H d p) : H d (BrownThree.corner p) :=
  hp.sub (hp.comp (H.yy.sub H.xx) H.yy H.zz)

theorem H.simultaneous (hp : H (2*d) p) (x y z : ℚ) :
    p (-x) (-y) (-z) = p x y z := by
  simpa only [neg_one_mul,pow_mul,neg_one_sq,one_pow,one_mul] using hp.homog (-1) x y z

theorem Front.edge (hp : Front p) : Quad (BrownThree.edge p) := by
  constructor
  · intro x y z
    unfold BrownThree.edge
    rw [show -x- -z=-(x-z) by ring,show -x- -y+ -z=-(x-y+z) by ring,hp.fst,hp.snd,hp.trd]
  · intro x y z
    unfold BrownThree.edge
    rw [show z-x=-(x-z) by ring,hp.snd,show z-y+x=x-y+z by ring]
  · intro x y z
    unfold BrownThree.edge
    rw [show z-x=-(x-z) by ring,show y-x- -x=y by ring,
      show y-x- -(x-z)+ -x=-(x-y+z) by ring,hp.fst,hp.trd,hp.exch]

theorem Quad.sub (hq : Quad q) (hs : Quad s) : Quad (fun a b c => q a b c - s a b c) := by
  constructor
  · intro x y z; simp only [hq.neg,hs.neg]
  · intro x y z; rw [hq.rev x,hs.rev x]
  · intro x y z; rw [hq.rot x,hs.rot x]

theorem Quad.pivot (hq : Quad q) (x y z : ℚ) : q (y-x) y (y-z) = q x y z := by
  calc
    _ = q (z-y) (-y) (x-y) := by
      rw [hq.rev,← hq.neg (y-z) y (y-x),neg_sub,neg_sub]
    _ = q (y-x) (z-x) (-x) := by
      rw [hq.rot (y-x) (z-x) (-x)]
      congr 1 <;> ring
    _ = q x y z := (hq.rot _ _ _).symm

theorem Quad.unedge (hq : Quad q) : Front (BrownThree.unedge q) := by
  have y' (x y z : ℚ) : BrownThree.unedge q x (-y) z = BrownThree.unedge q x y z := by
    unfold BrownThree.unedge
    rw [hq.rev]
    congr 1 <;> ring
  have z' (x y z : ℚ) : BrownThree.unedge q x y (-z) = BrownThree.unedge q x y z := by
    unfold BrownThree.unedge
    rw [← hq.pivot ((x+y+z)/2) x ((x-y+z)/2),hq.rev]
    congr 1 <;> ring
  refine ⟨?_,y',z',?_⟩
  · intro x y z
    rw [← y' (-x) y z,← z' (-x) (-y) z]
    unfold BrownThree.unedge
    rw [← hq.neg ((x+y+z)/2) x ((x-y+z)/2)]
    congr 1 <;> ring
  · intro x y z
    rw [← y' y x z]
    unfold BrownThree.unedge
    rw [hq.rot ((x+y+z)/2) x ((x-y+z)/2)]
    rw [← hq.neg ((y+ -x+z)/2) y ((y- -x+z)/2)]
    congr 1 <;> ring

theorem Quad.corner_r (_hq : Quad q) (x y z : ℚ) :
    corner q (y-x) y z = -corner q x y z := by
  unfold corner
  rw [show y-(y-x)=x by ring]
  ring

theorem Quad.corner_s (hq : Quad q) (x y z : ℚ) :
    corner q x y (y-z) = -corner q x y z := by
  unfold corner
  rw [hq.pivot,show q x y (y-z)=q (y-x) y z by
    simpa only [sub_sub_cancel] using (hq.pivot (y-x) y z)]
  ring

theorem Quad.corner_n (hq : Quad q) (x y z : ℚ) :
    corner q (-x) (-y) (-z) = corner q x y z := by
  unfold corner
  rw [show -y - -x = -(y-x) by ring,hq.neg,hq.neg]

end
end BrownThree
