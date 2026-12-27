import FourShiftTriangle

/-! # Two reflections give a nonzero period on the affine triangle -/
namespace TasakaFour.Column.Pentagon
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series Square
variable {f g : Bi} {a b s t : ℚ}

def Invisible (s : ℚ) (f : Bi) : Prop :=
  ∀ x y t : ℚ, x+y=s → pairShift f x y t = 0

namespace Invisible
open Along
variable (h : Invisible s f) (p : Edge f)
include p h

theorem mirror (x y z : ℚ) (v : x+y+z=s) :
    triangle f x y z = triangle f (x+z) (y+z) z := by
  by_cases hz : z=0
  · simp only [hz,add_zero]
  let g := fun u : ℚ => triangle f u (s-z-u) z - triangle f (u+z) (s-u) z
  have pg : Along g :=
    (p.eval coord ((cn (s-z)).sub coord) (cn z)).sub
      (p.eval (coord.add (cn z)) ((cn s).sub coord) (cn z))
  have per (u : ℚ) : g (u+z) = g u := by
    have m := h (u+z) (s-z-u) z (by ring)
    rw [pairShift,p.flip (s-z-u+z),p.flip (s-z-u-z),show u+z-z=u by ring,
      show s-z-u+z=s-u by ring,show s-z-u-z=s-z-(u+z) by ring] at m
    unfold g
    rw [show s-(u+z)=s-z-u by ring]
    linear_combination -2*m
  have e := pg.fixed hz per x y
  unfold g at e
  rw [show s-z-x=y by linarith,show s-z-y=x by linarith,
    show s-x=y+z by linarith,show s-y=x+z by linarith,
    p.flip y x,p.flip (y+z) (x+z)] at e
  linear_combination e/2

theorem third (x y z : ℚ) (v : x+y+z=s) :
    triangle f x y z = -triangle f (s-x) (s-y) (-z) := by
  rw [h.mirror p x y z v,p.even,p.flip (s-x),neg_neg,
    show x+z=s-y by linarith,show y+z=s-x by linarith]

theorem first (x y z : ℚ) (v : x+y+z=s) :
    triangle f x y z = -triangle f (-x) (s-y) (s-z) := by
  have e := h.third p y z x (by linarith)
  unfold triangle at *
  linear_combination e

theorem second (x y z : ℚ) (v : x+y+z=s) :
    triangle f x y z = -triangle f (s-x) (-y) (s-z) := by
  have e := h.third p z x y (by linarith)
  unfold triangle at *
  linear_combination e

theorem shift (x y z : ℚ) (v : x+y+z=s) :
    triangle f (x+s) (y-s) z = triangle f x y z := by
  rw [h.first p x y z v,h.second p (-x) (s-y) (s-z) (by linarith),
    show s- -x=x+s by ring,show -(s-y)=y-s by ring,sub_sub_cancel,neg_neg]

theorem flat (hs : s≠0) (x y z : ℚ) (v : x+y+z=s) : triangle f x y z = 0 := by
  let g := fun u : ℚ => triangle f u (x+y-u) z
  have pg : Along g := p.eval coord ((cn (x+y)).sub coord) (cn z)
  have per (u : ℚ) : g (u+s) = g u := by
    rw [show g (u+s)=triangle f (u+s) (x+y-u-s) z by unfold g; rw [sub_add_eq_sub_sub]]
    exact h.shift p _ _ _ (by linarith)
  have e := pg.fixed hs per x y
  unfold g at e
  rw [add_sub_cancel_left,add_sub_cancel_right,p.flip y] at e
  exact neg_eq_self.mp e.symm

end Invisible
#print axioms TasakaFour.Column.Pentagon.Invisible.flat
end
end TasakaFour.Column.Pentagon
