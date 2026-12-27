import FourAffineTriangle

/-! # The shifted sum determines an even alternating polynomial -/
namespace TasakaFour.Column.Pentagon
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series Square
variable {f g : Bi} {a b s t : ℚ}

namespace Edge
open Along
variable (p : Edge f) (hs : s ≠ 0)
include p

theorem reflect (v : ∀ x y z, x+y+z=s → triangle f x y z = 0)
    (x u : ℚ) :
    f x (s-u) - f x (s+u) = f (u-x) (s-u) - f (u-x) (s+u) := by
  have e := v x (u-x) (s-u) (by ring)
  have r := v (-x) (-(u-x)) (s+u) (by ring)
  rw [triangle,p.neg,p.last,p.neg,p.last,p.swap (s+u)] at r
  rw [triangle,p.swap (s-u)] at e
  linear_combination r-e

theorem two_steps (v : ∀ x y z, x+y+z=s → triangle f x y z = 0)
    (x u : ℚ) : f x (s-u) = f x (s+u) := by
  by_cases hu : u=0
  · simp [hu]
  let g := fun y : ℚ => f y (s-u) - f y (s+u)
  have pg : Along g := (p.poly coord (cn _)).sub (p.poly coord (cn _))
  have per (y : ℚ) : g (y+u) = g y := by
    unfold g
    rw [p.reflect v (y+u) u,show u-(y+u)= -y by ring,p.neg,p.neg]
  have e := pg.fixed hu per x 0
  simpa only [g,p.axis,sub_zero,sub_eq_zero] using e

include hs

theorem of_flat (v : ∀ x y z, x+y+z=s → triangle f x y z = 0) (x y : ℚ) :
    f x y = 0 := by
  have per (a : ℚ) : f x (a+(2*s)) = f x a := by
    have e := p.two_steps v x (a+s)
    rw [show s-(a+s)= -a by ring,show s+(a+s)=a+2*s by ring,p.last] at e
    exact e.symm
  rw [(p.poly (cn x) coord).fixed (mul_ne_zero (by norm_num : (2:ℚ)≠0) hs) per y 0,
    p.swap x 0,p.axis,neg_zero]

theorem of_invisible (h : Invisible s f) (x y : ℚ) : f x y = 0 :=
  p.of_flat hs (h.flat p hs) x y

theorem recover (q : Edge g)
    (h : ∀ x y t, x+y=s → pairShift f x y t = pairShift g x y t) : f=g := by
  funext x y
  apply sub_eq_zero.mp
  refine (p.sub q).of_invisible hs ?_ x y
  intro a b t u
  have e := h a b t u
  simp only [pairShift,triangle] at e ⊢
  linear_combination e

end Edge
#print axioms TasakaFour.Column.Pentagon.Edge.of_flat
#print axioms TasakaFour.Column.Pentagon.Edge.recover
end
end TasakaFour.Column.Pentagon
