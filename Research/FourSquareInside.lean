import FourSquareFaces

/-! # Interior part of the quadrilateral trace -/
namespace TasakaFour.Column.Square
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series
variable {n b r a i j k l : ℕ} {F G : Tensor} {P : Triple.Form}

def roll (F : Tensor) (x y z a b : ℕ) := rotateThree (fun i j k => F i j k b) a x y z

theorem two_add (f g : Slice) (a b : ℕ) :
    two (fun i j => f i j + g i j) a b = two f a b + two g a b := by
  simp only [two,jump,add_sub_add_comm,mul_add,sum_add_distrib]
  ring

theorem two_sub (f g : Slice) (a b : ℕ) :
    two (fun i j => f i j - g i j) a b = two f a b - two g a b := by
  have e := two_add (fun i j => f i j - g i j) g a b
  simp only [sub_add_cancel] at e
  linear_combination -e

theorem two_turn (f : Slice) (a b : ℕ) :
    two (fun i j => f i j + f j i) a b = f b a + f a b := by
  have h (i j : ℕ) : f i j + f j i - (f j i + f i j) = 0 := by ring
  simp only [two,jump,h,mul_zero,sum_const_zero,add_zero]

def spreadCoeff (F : Tensor) (a b : ℕ) : Triple.Form := fun x y z =>
  roll F x y z a b - roll (first F) x y z a b - roll (first F) x y z b a

theorem turn_spread (F : Tensor) (x y z a b : ℕ) :
    two (fun i j => spreadCoeff F i j x y z) a b =
    two (roll F x y z) a b - roll (first F) x y z b a - roll (first F) x y z a b := by
  simp only [spreadCoeff,sub_sub,two_sub,two_turn]

theorem trace_inside (h : System n F) (b a x y z : ℕ) :
    trace (tensor F b) (a+1) (x+1) (y+1) (z+1) =
      two (fun i j => spreadCoeff F i j x y z) a b := by
  rw [trace,mix_inside h,mix_inside h,mix_inside h,turn_spread]
  have u (i j k : ℕ) : first F i j k a =
      fullSum (fun p q => F p q i k) a j - fullSum (fun p q => F p q j k) a i :=
    shear_full (h.jac k) _ _ _
  have e : roll F x y z =
      fun t d => F x y (z+t+1) d + F y z (x+t+1) d + F z x (y+t+1) d := by
    funext t d
    simp only [roll,rotateThree,add_comm t z,add_comm t x,add_comm t y]
  rw [e,two_add,two_add]
  simp only [roll,rotateThree,u,add_comm a x,add_comm a y,add_comm a z,
    add_comm b x,add_comm b y,add_comm b z]
  linear_combination -(h.jac (a+b+1)).cycle x y z

#print axioms TasakaFour.Column.Square.trace_inside
end
end TasakaFour.Column.Square
