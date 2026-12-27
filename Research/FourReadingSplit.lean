import FourReadingSymmetry

/-! # Two symmetric functions for the unprojected shift equation -/
namespace TasakaFour.Column.Pentagon
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series Square
variable {f g : Bi} {a b s t : ℚ}
variable {F G : Tensor} {n i j k l r d : ℕ}
variable {U : Q4}

def other (n : ℕ) (F : Tensor) (U : Q4) : Q4 := fun t x y z =>
  residue n F U t ((x+y+z)/2) ((x-y-z)/2) ((y-x-z)/2) ((z-x-y)/2)

namespace planeSum
variable (h : System n F) (u : planeSum n F U)

theorem recover (t a b c d : ℚ) (v : a+b+c+d=0) :
    joint n F t a b c d = other n F U t (a+b) (a+c) (a+d) + U t (a+b) (a-b) (c-d) := by
  rw [other,show ((a+b)+(a+c)+(a+d))/2=a by linarith,
    show ((a+b)-(a+c)-(a+d))/2=b by linarith,
    show ((a+c)-(a+b)-(a+d))/2=c by linarith,
    show ((a+d)-(a+b)-(a+c))/2=d by linarith,residue,sub_add_cancel]

include h u
theorem total (t : ℚ) : Total (other n F U t) := by
  let V := other n F U t
  have ex (x y z : ℚ) : V x y z = V y x z := by
    unfold V other
    rw [u.exchange h _ _ _ _ _ (by ring),add_comm y x,show z-y-x=z-x-y by ring]
  have la (x y z : ℚ) : V x y z = V x z y := by
    unfold V other
    rw [u.last h _ _ _ _ _ (by ring),show x+z+y=x+y+z by ring,show x-z-y=x-y-z by ring]
  have f (x y z : ℚ) : V (-x) y z = V x y z := by
    unfold V other
    rw [show (-x+y+z)/2= -((x-y-z)/2) by ring,show (-x-y-z)/2= -((x+y+z)/2) by ring,
      show (y- -x-z)/2= -((z-x-y)/2) by ring,show (z- -x-y)/2= -((y-x-z)/2) by ring,
      u.neg h,u.sw h,u.last h _ _ _ _ _ (by ring)]
  have s (x y z : ℚ) : V x (-y) z = V x y z := by rw [ex,f,ex]
  exact ⟨⟨f,s,fun x y z => (la x y (-z)).trans ((s x z y).trans (la x z y)),ex⟩,la⟩

end planeSum

theorem decomposition (h : System n F) :
    ∃ U V : Q4, planeSum n F U ∧ (∀ t, Total (V t)) ∧
      ∀ t a b c d, a+b+c+d=0 →
        joint n F t a b c d = V t (a+b) (a+c) (a+d) + U t (a+b) (a-b) (c-d) := by
  obtain ⟨U,u⟩ := planes h
  exact ⟨U,other n F U,u,u.total h,planeSum.recover⟩

#print axioms TasakaFour.Column.Pentagon.decomposition
end
end TasakaFour.Column.Pentagon
