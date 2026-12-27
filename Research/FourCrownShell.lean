import FourCrownDivide

/-! The six forced triangle factors and the seven edge factors. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

structure Frame (f : Tri) : Prop where
  poly : Poly3 f
  odd : ∀ t x y, f (-t) x y = -f t x y
  flip : ∀ t x y, f t (-x) (-y) = f t x y
  anti : ∀ t x y, f t y x = -f t x y
  mirror : ∀ t x y, f t x (x-y) = -f t x y
  edge : ∀ x y, f x x y = 0

theorem Leader.frame (h : Leader f) : Frame f :=
  ⟨h.poly,h.odd,h.flip,h.anti,h.mirror,h.edge⟩

def disc (x y : ℂ) := x*y*(x-y)*(x+y)*(2*x-y)*(x-2*y)
def fence (t x y : ℂ) := t*(t^2-x^2)*(t^2-y^2)*(t^2-(x-y)^2)
def shell (t x y : ℂ) := disc x y * fence t x y

namespace Frame
variable (h : Frame f)
include h

theorem diagonal (t x : ℂ) : f t x x = 0 := by linear_combination h.anti t x x / 2

theorem axis (t x : ℂ) : f t x 0 = 0 := by
  have u := h.mirror t x 0
  rw [sub_zero,h.diagonal] at u
  exact neg_eq_zero.mp u.symm

theorem opp (t y : ℂ) : f t (-y) y = 0 := by
  have e := h.flip t y (-y)
  rw [neg_neg] at e
  linear_combination (h.anti t y (-y) + e)/2

theorem mid (t y : ℂ) : f t (2*y) y = 0 := by
  have u := h.mirror t (2*y) y
  rw [show 2*y-y=y by ring] at u
  linear_combination u/2

theorem diff (x y : ℂ) : f (x-y) x y = 0 := by
  have a := h.mirror (x-y) x y
  rw [h.anti,h.edge] at a
  simpa using a.symm

theorem triangle_div : DivBy f (fun _ x y => disc x y) := by
  have a := DivBy.start h.poly h.axis
  have b := a.addX 0 (fun t y => by rw [zero_mul,h.anti,h.axis,neg_zero]) (by norm_num)
  have c := b.addX 1 (fun t y => by rw [one_mul,h.diagonal]) (by norm_num)
  have d := c.addX (-1) (fun t y => by rw [neg_one_mul,h.opp]) (by norm_num)
  have e := d.addX 2 h.mid (by norm_num)
  have j := e.addX (1/2) (fun t y => by
    have s := h.mid t (1/2*y)
    rw [show 2*(1/2*y)=y by ring] at s
    rw [h.anti,s,neg_zero]) (by norm_num)
  obtain ⟨q,pq,r⟩ := j.quot
  refine ⟨?_,fun t x y => q t x y * (1/2),fun _ _ _ a b c =>
    (pq _ _ _ a b c).mul (Poly.cn _),?_⟩
  · intro _ _ _ _ b c
    exact ((((b.mul c).mul (b.sub c)).mul (b.add c)).mul
      (((Poly.cn 2).mul b).sub c)).mul (b.sub ((Poly.cn 2).mul c))
  intro t x y
  rw [r,disc]
  ring

end Frame
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Frame.triangle_div

end
end TasakaFour.EvenRows.Graph.EdgeOrder
