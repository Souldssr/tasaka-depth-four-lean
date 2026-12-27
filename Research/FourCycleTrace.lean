import FourHighestMatch
import BrownDifference

/-!
# Cyclic identities for a pair of skew forms

The polynomial R comes from a binary right null vector. An even projection
of its trace already implies the full relation by translation in x. For
each form P of zero trace we construct a symmetric cyclic polynomial turn P.
-/
namespace TasakaFour.SliceForm
noncomputable section
open Finset BrownThree
variable {n d k : ℕ} {f g h : Binary}

structure Parity (f : Binary) : Prop where
  even : ∀ x y, f (-x) y = f x y
  skew : ∀ x y, f x y = -f y x

theorem Parity.ev (p : Parity f) (x y : ℚ) : f x (-y) = f x y := by
  rw [p.skew x (-y),p.even,p.skew y x,neg_neg]

def trace3 (f : Binary) (x y : ℚ) := f x y + f y (-x-y) + f (-x-y) x

def turn (f : Binary) (x y : ℚ) := y*f x y + (-x-y)*f x (-x-y)

theorem Parity.translate (p : Parity f) (x y : ℚ) :
    trace3 f (x+y) (-y) = -trace3 f x y := by
  unfold trace3
  rw [show -(x+y)- -y= -x by ring,p.ev,p.even y (-x),p.ev y x,p.even x (x+y),
    show -x-y= -(x+y) by ring,p.ev,p.even (x+y) x,p.skew (x+y) y,p.skew y x,p.skew x (x+y)]
  ring

theorem Parity.trace (p : Parity f) (h : Hom n f) (t : ∀ x y, evenPart (trace3 f) x y = 0) :
    ZeroTrace f := by
  have ht : Hom n (trace3 f) :=
    (h.add (h.comp H.yy third_hom H.zz)).add (h.comp third_hom H.xx H.zz)
  have q (x y : ℚ) (_ : ℚ) : trace3 f (x+y) y = trace3 f x y := by
    have e := t (x+y) y
    rw [evenPart,p.translate] at e
    linarith
  intro x y
  change trace3 f x y = 0
  rw [H.period ht q x y 0,trace3,neg_zero,zero_sub,p.ev,p.even,p.skew y 0]
  have z := p.skew y y
  linarith

theorem Hom.turn (h : Hom n f) : Hom (n+1) (SliceForm.turn f) := by
  rw [Nat.add_comm]
  exact (H.yy.mul h).add (third_hom.mul (h.comp H.xx third_hom H.zz))

theorem Parity.turn_cycle (p : Parity f) (t : ZeroTrace f) : Cycle (turn f) := by
  intro x y
  unfold turn
  rw [show -y-(-x-y)=x by ring,p.skew y x,p.skew x (-x-y)]
  linear_combination (x+y) * t x y

theorem Parity.turn_sym (p : Parity f) (t : ZeroTrace f) : Symmetric (turn f) := by
  intro x y
  rw [p.turn_cycle t x y]
  unfold turn
  rw [show -y-(-x-y)=x by ring,show -y-x= -x-y by ring]
  ring

theorem Parity.trace_eval (p : Parity f) (t : ZeroTrace f) (x y : ℚ) :
    (x-y)*turn f x y = y^2*f y (-x-y) - x^2*f x (-x-y) + x*y*f x y := by
  rw [turn,p.skew x (-x-y)]
  linear_combination -y^2 * t x y

def joint (p R : Binary) (x y : ℚ) :=
  (cube x y)^2 * turn p x y - 12 * turn R x y

variable {p R : Binary}
theorem joint_hom (hp : Hom n p) (hr : Hom (n+6) R) : Hom (n+7) (joint p R) := by
  have h : Hom 6 (fun x y => (cube x y)^2) := Hom.pow cube_hom 2
  have z : Hom (n+7) (fun x y => (cube x y)^2*turn p x y) := by
    rw [show n+7=6+(n+1) by omega]
    exact h.mul (Hom.turn hp)
  exact z.sub ((Hom.turn hr).scale 12)

theorem joint_cycle (pp : Parity p) (pr : Parity R) (tp : ZeroTrace p) (tr : ZeroTrace R) :
    Cycle (joint p R) := by
  intro x y
  unfold joint
  rw [pp.turn_cycle tp x y,pr.turn_cycle tr x y,cube,cube]
  ring

theorem joint_sym (pp : Parity p) (pr : Parity R) (tp : ZeroTrace p) (tr : ZeroTrace R) :
    Symmetric (joint p R) := by
  intro x y
  unfold joint
  rw [pp.turn_sym tp x y,pr.turn_sym tr x y,cube,cube]
  ring

#print axioms TasakaFour.SliceForm.Parity.trace
#print axioms TasakaFour.SliceForm.Parity.trace_eval

end
end TasakaFour.SliceForm
