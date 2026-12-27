import FourSquarePairs

/-! # The quadrilateral with opposite sides paired -/
namespace TasakaFour.Column.Square
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series
variable {n b r a i j k l : ℕ} {F G : Tensor} {P : Triple.Form}

def frame (d : ℕ) (G : Tensor) : Q3 := fun x y z =>
  matchPair (four d G) x (y-z) (x-y) z

theorem frame_h (d : ℕ) (G : Tensor) : H (2*d) (frame d G) := by
  have m := four_h d G H.xx (H.xx.sub H.yy) (H.yy.sub H.zz) H.zz
  have v := four_h d G H.xx H.zz (H.yy.sub H.zz) (H.xx.sub H.yy)
  unfold frame matchPair
  simpa only [div_eq_inv_mul] using (m.add v).scale (3:ℚ)⁻¹

theorem frame_quad (h : System n F) (d b : ℕ) :
    BrownThree.Quad (frame d (tensor F b)) := by
  let R := four d (tensor F b)
  have q : law R := four_law h d b
  have u (i j k l : ℚ) : matchPair R i j k l = matchPair R i (-j) k l := by
    simp only [R,matchPair,four,tri,pile,mono_neg]
  have v (i j k l : ℚ) : matchPair R i j k l = matchPair R i j (-k) l := by
    simp only [R,matchPair,four,tri,pile,mono_neg]
  have w (i j k l : ℚ) : matchPair R i j k l = matchPair R (-i) j k (-l) := by
    simp only [R,matchPair,four,tri,pile,mono_neg]
  refine ⟨(frame_h d _).simultaneous,?_,?_⟩
  · intro x y z
    change matchPair R x (y-z) (x-y) z = matchPair R z (y-x) (z-y) x
    rw [q.left,q.flip,q.left (x-y) z,u z (x-y),v z _ (y-z),neg_sub,neg_sub]
  intro x y z
  change matchPair R x (y-z) (x-y) z = matchPair R (y-x) (z-x- -x) (y-x-(z-x)) (-x)
  rw [q.left,q.flip,w,neg_sub,show z-x- -x=z by ring,show y-x-(z-x)=y-z by ring]

theorem frame_diff (h : System n F) (d b : ℕ) (x y z : ℚ) :
    frame d (tensor F b) x y z - frame d (tensor F b) x y (y-z) =
    four d (tensor F b) x (x-y) (y-z) z := by
  rw [frame,frame,sub_sub_cancel,(four_law h _ _).recover]

theorem frame_both (h : System n F) (d b : ℕ) (x y z : ℚ) :
    let Q := frame d (tensor F b)
    Q x y z - Q x y (y-z) + (Q (-x) y z - Q (-x) y (y-z)) =
    2 * four d (mix (tensor F b)) x y (y-z) z := by
  dsimp only
  rw [frame_diff h,frame_diff h,← four_shift]
  have m : four d (tensor F b) x (x-y) (y-z) z =
      four d (tensor F b) x (y-x) (y-z) z := by
    rw [show x-y= -(y-x) by ring]
    simp only [four,tri,pile,mono_neg]
  have n : four d (tensor F b) (-x) (-x-y) (y-z) z =
      four d (tensor F b) x (y+x) (y-z) z := by
    rw [show -x-y= -(y+x) by ring]
    simp only [four,tri,pile,mono_neg]
  rw [m,n]
  ring

#print axioms TasakaFour.Column.Square.frame_quad
#print axioms TasakaFour.Column.Square.frame_both
end
end TasakaFour.Column.Square
