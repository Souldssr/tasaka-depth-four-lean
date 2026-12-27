import FourReadingSplit

/-! # A single zero slot reads the original form on a four-variable plane -/
namespace TasakaFour.Column.Pentagon
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series Square
variable {f g : Bi} {a b s t : ℚ}
variable {F G : Tensor} {n i j k l r d : ℕ}

namespace Edge
variable (p : Edge f)
include p

theorem boundary (s t : ℚ) :
    pairShift f 0 s t = (f t (t+s) - f (t-s) t)/2 := by
  have e : f t t = 0 := neg_eq_self.mp (p.swap _ _).symm
  have z (x : ℚ) : f x 0 = 0 := by rw [p.swap,p.axis,neg_zero]
  simp only [pairShift,triangle,zero_add,zero_sub,p.neg,p.last,p.axis,e,z,
    show s-t= -(t-s) by ring,add_comm s t,p.swap s t,p.swap t (t-s)]
  ring

theorem boundary_iff (s : ℚ) :
    (∀ t, pairShift f 0 s t = 0) ↔ ∀ t, f t (t+s) = 0 := by
  constructor
  · intro e
    by_cases ne : s=0
    · intro t
      rw [ne,add_zero]
      exact neg_eq_self.mp (p.swap _ _).symm
    have per (t : ℚ) : f (t+s) (t+s+s) = f t (t+s) := by
      have a := e (t+s)
      rw [p.boundary,add_sub_cancel_right] at a
      linarith
    intro t
    have a := (p.poly Along.coord (Along.coord.add (Along.cn s))).fixed ne per t 0
    exact a.trans (p.axis _)
  intro h t
  have v := h (t-s)
  rw [sub_add_cancel] at v
  rw [p.boundary,h,v,sub_zero,zero_div]

end Edge

theorem end_empty (n : ℕ) (F : Tensor) (t s c d : ℚ) :
    reading n F t c d 0 s = 0 := by
  have z : endPair n F 0 s = 0 := by
    funext x y
    unfold endPair base four
    change _ = (0 : ℚ)
    apply sum_eq_zero
    intro i _
    apply mul_eq_zero_of_left
    unfold tri pile
    apply sum_eq_zero
    intro j _
    apply sum_eq_zero
    rintro (_|k) _
    · simp [positive]
    · simp [mono]
  simp [reading,z,pairShift,triangle]

theorem joint_boundary (h : System n F) (s t c d : ℚ) :
    joint n F t 0 s c d =
      (base n F t (t+s) c d - base n F (t-s) t c d)/2 := by
  rw [joint,end_empty,add_zero]
  exact (edge_end h c d).boundary s t

theorem joint_corner (h : System n F) :
    (∀ t s c d : ℚ, s+c+d=0 → joint n F t 0 s c d = 0) ↔
    (∀ x y c d : ℚ, x+y+c+d=0 → base n F x y c d = 0) := by
  constructor
  · intro u x y c d v
    have r (t : ℚ) : pairShift (endPair n F c d) 0 (x+y) t = 0 := by
      have l := u t (x+y) c d v
      rw [joint,end_empty,add_zero] at l
      exact l
    have e := ((edge_end h c d).boundary_iff _).mp r (-x)
    rw [(edge_end h c d).neg,show -x+(x+y)=y by ring] at e
    exact e
  intro u t s c d v
  rw [joint,end_empty,add_zero]
  apply ((edge_end h c d).boundary_iff s).mpr
  intro x
  rw [← (edge_end h c d).neg]
  exact u _ _ _ _ (by linarith)

#print axioms TasakaFour.Column.Pentagon.joint_boundary
#print axioms TasakaFour.Column.Pentagon.joint_corner
end
end TasakaFour.Column.Pentagon
