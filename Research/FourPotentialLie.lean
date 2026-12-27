import FourPotentialAct

/-! # Commutators of the three binary operators -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}

def along (G : Tensor) (x y : ℕ) : Slice := fun w a =>
  actThree G w a x y - actThree G w a y x

def inter (G : Tensor) (x y : ℕ) : Slice := fun w a =>
  actTwo G w x y a - actTwo G w y x a

theorem two_sub (g h : Slice) (x y : ℕ) :
    two (fun i j => g i j - h i j) x y = two g x y - two h x y := by
  rw [two,two,two,jump_sub]
  ring

theorem across (G : Tensor) (x y a b : ℕ) :
    two (inter G x y) a b = actThree G b x y a - actThree G b y x a :=
  two_sub (fun i j => actTwo G i x y j) (fun i j => actTwo G i y x j) a b

namespace Potential
variable (h : Potential G)
include h

theorem comm_along (x y a b : ℕ) : along G x y a b =
    lowerSum (fun i j => termM (delta G) i j y b) x a -
    lowerSum (fun i j => termM (delta G) i j x b) y a := by
  rw [along,h.three_sum,h.three_sum,h.two_sum,h.two_sum,h.one_right a b x y]
  simp only [termM,lowerSum,mul_sub,sum_sub_distrib]
  ring

theorem comm_inter (x y a b : ℕ) : inter G x y a b =
    lowerSum (fun i j => first (delta G) i j b y - delta G i j b y) x a -
    lowerSum (fun i j => first (delta G) i j b x - delta G i j b x) y a := by
  rw [inter,h.two_sum,h.two_sum,one_sum,one_sum,h.left a x y b]
  simp only [h.last _ _ y b,h.last _ _ x b,lowerSum,mul_sub,sum_sub_distrib]
  ring

theorem side_split (x y a b : ℕ) : side (delta G) x y a b =
    along G x y a b + along G x y b a - inter G x y a b := by
  rw [h.comm_along,h.comm_along,h.comm_inter]
  simp only [side,input,termM,termL,lowerSum,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib]
  ring

theorem two_side (x y a b : ℕ) : two (side (delta G) x y) a b =
    along G x y a b + along G x y b a -
      (actThree G b x y a - actThree G b y x a) := by
  have e : side (delta G) x y = fun i j => along G x y i j +
      along G x y j i - inter G x y i j :=
    funext fun i => funext fun j => h.side_split x y i j
  rw [e,two_sub,across,two,jump_vanish (fun i j _ => add_comm _ _)]
  ring

end Potential

def word (G : Tensor) : Tensor := fun a b c d => actThree G d a b c

def nested (T : Tensor) : Tensor := fun a b x y =>
    T a b x y - T a b y x - T a x y b + T a y x b -
    T b x y a + T b y x a + T x y b a - T y x b a

theorem Potential.nested_value (h : Potential G) (a b x y : ℕ) :
    nested (word G) a b x y =
      wedge (fun i j => output (delta G) i j b a) x y - two (side (delta G) x y) b a := by
  rw [← h.three_end,h.two_side]
  unfold nested word along
  ring

theorem Potential.closed_iff (h : Potential G) :
    ClosedEq (delta G) ↔ ∀ a b x y, nested (word G) a b x y = 0 := by
  constructor
  · intro u a b x y
    rw [h.nested_value,u x y b a,sub_self]
  intro u x y a b
  exact sub_eq_zero.mp ((h.nested_value b a x y).symm.trans (u b a x y))

#print axioms TasakaFour.Column.Curvature.Potential.nested_value
#print axioms TasakaFour.Column.Curvature.Potential.closed_iff
end
end TasakaFour.Column.Curvature
