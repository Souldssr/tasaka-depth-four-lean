import FourSquareFrame

/-! # Reduction to the symmetric vertex and edge polynomials -/
namespace TasakaFour.Column.Square
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series
variable {n b r a i j k l : ℕ} {F G : Tensor} {P : Triple.Form}

theorem six_pairs {Q : Q3} (v : BrownThree.Quad Q) (x y z : ℚ) :
    let f : Q3 := fun t u w => Q t u w - Q t u (u-w) +
      (Q (-t) u w - Q (-t) u (u-w))
    BrownThree.defect Q x y z = f x y z + f x (z-y) (-y) + f x (-z) (y-z) := by
  dsimp only
  unfold BrownThree.defect cycQ
  have t (u w s : ℚ) : Q u w s = Q (-u) (-w) (-s) := (v.neg _ _ _).symm
  rw [show z-y- -y=z by ring,show -z-(y-z) = -y by ring,
    t x y (y-z), t (-x) y (y-z),t x (z-y) z,t (-x) (z-y) z,
    t x (-z) (-y),t (-x) (-z) (-y)]
  simp only [neg_neg,neg_sub]
  ring

theorem frame_closed (h : System n F) (d b : ℕ) :
    BrownThree.defect (frame d (tensor F b)) = 0 := by
  funext u y z
  rw [six_pairs (frame_quad h _ _)]
  dsimp only [Pi.zero_apply]
  rw [frame_both h,frame_both h,frame_both h,show z-y- -y=z by ring,
    show -z-(y-z)= -y by ring,show z-y= -(y-z) by ring]
  have e := mix_plane h b d u y (z-y)
  rw [show y+(z-y)=z by ring,show z-y= -(y-z) by ring] at e
  simp only [four,tri,pile,mono_neg] at e ⊢
  linear_combination 2*e

theorem frame_split (h : System n F) (d b : ℕ) :
    ∃ U S : Q3, H (2*d) U ∧ Total U ∧ H (2*d) S ∧ Total S ∧
      frame d (tensor F b) = vertex U + BrownThree.edge S :=
  (frame_quad h d b).decompose (frame_h _ _) (frame_closed h d b)

#print axioms TasakaFour.Column.Square.frame_closed
#print axioms TasakaFour.Column.Square.frame_split
end
end TasakaFour.Column.Square
