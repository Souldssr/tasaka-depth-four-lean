import FourCycleTrace

/-! # The two binomial shift identities yield the cyclic obstruction -/
namespace TasakaFour.SliceForm
noncomputable section
open Finset BrownThree
variable {n d k : ℕ} {f g h : Binary}

def slide (f : Binary) (x y : ℚ) :=
  ((x+y)^2*f (x+y) y + (x-y)^2*f (x-y) y)/2 - x^2*f x y

def lift (g : Binary) (x y : ℚ) := x^2*y^2*g x y

theorem lift_hom (hg : Hom n g) : Hom (n+4) (lift g) := by
  rw [Nat.add_comm]
  exact ((H.xx.pow 2).mul (H.yy.pow 2)).mul hg

theorem Parity.lifted (p : Parity g) : Parity (SliceForm.lift g) := by
  constructor
  · intro x y; rw [lift,lift,p.even,neg_sq]
  · intro x y; rw [lift,lift,p.skew x y]; ring

theorem Parity.slide_lift (p : Parity g) (x y : ℚ) :
    y^2*slide g x y =
      (SliceForm.lift g (-x-y) y + SliceForm.lift g (-x+y) y)/2 - SliceForm.lift g x y := by
  unfold slide SliceForm.lift
  rw [show -x-y= -(x+y) by ring,show -x+y= -(x-y) by ring,p.even,p.even]
  ring

def BinaryLaw (g : Binary) : Prop :=
  ∀ x y, lift g x y = x^2*slide g y x - y^2*slide g x y

theorem BinaryLaw.trace (e : BinaryLaw g) (p : Parity g) (hg : Hom n g) :
    ZeroTrace (lift g) := by
  apply p.lifted.trace (lift_hom hg)
  intro x y
  have t := e x y
  rw [p.slide_lift,p.slide_lift,p.lifted.skew y x,show -y-x= -x-y by ring,
    show -y+x= -(-x+y) by ring,p.lifted.even] at t
  unfold evenPart trace3
  rw [p.lifted.ev x y,p.lifted.even y _,show -x- -y= -x+y by ring,
    p.lifted.skew y (-x-y),p.lifted.skew y (-x+y)]
  linear_combination -t

theorem BinaryLaw.turn_lift (e : BinaryLaw g) (p : Parity g) (hg : Hom n g) (x y : ℚ) :
    evenPart (fun a b => (a-b)*turn (lift g) a b) x y =
      x^2*y^2*(slide g x y - slide g y x) := by
  have tr := e.trace p hg
  have t := e x y
  have a := p.slide_lift x y
  have b := p.slide_lift y x
  rw [p.lifted.skew y x,show -y-x= -x-y by ring,show -y+x= -(-x+y) by ring,p.lifted.even] at b
  simp only [evenPart,p.lifted.trace_eval tr,p.lifted.ev x y,p.lifted.even y,
    show -x- -y= -x+y by ring,neg_sq]
  rw [p.lifted.skew x (-x-y),p.lifted.skew x (-x+y),p.lifted.skew y (-x-y),p.lifted.skew y (-x+y)]
  linear_combination y^2*a - x^2*b - (x^2+y^2)*t

theorem Parity.turn_part (p : Parity f) (t : ZeroTrace f) (x y : ℚ) :
    evenPart (fun a b => (a-b)*(cube a b)^2*turn f a b) x y =
      x^2*y^2*(x^2-y^2)*slide f x y := by
  simp only [evenPart]
  rw [p.turn_sym t x y,p.turn_sym t x (-y)]
  simp only [turn,cube,show - -y-x = -(x-y) by ring,show -y-x= -(x+y) by ring,
    p.even y,p.ev y (x-y),p.ev y (x+y)]
  rw [p.skew y (x+y),p.skew y (x-y),p.skew y x,slide]
  ring

theorem joint_match (hp : Parity f) (tp : ZeroTrace f) (p : Parity g) (hg : Hom n g) (e : BinaryLaw g)
    (m : ∀ x y, -12 * (slide g x y - slide g y x) =
      6*x^2*y^2*f x y + (y^2-x^2)*slide f x y) :
    Match (joint f (lift g)) f := by
  intro x y
  have a := hp.turn_part tp x y
  have b := e.turn_lift p hg x y
  unfold evenPart at a b ⊢
  unfold joint
  linear_combination a - 12*b + x^2*y^2*m x y

#print axioms TasakaFour.SliceForm.BinaryLaw.trace
#print axioms TasakaFour.SliceForm.joint_match

end
end TasakaFour.SliceForm
