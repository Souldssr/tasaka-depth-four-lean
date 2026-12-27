import FourSquareUnique

/-! # The three-letter boundary determines the repeated arguments -/
namespace TasakaFour.Column.Square
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series
variable {n b r a i j k l : ℕ} {F G : Tensor} {P : Triple.Form}
variable {U S : Q3} {d : ℕ} {R : Q4}

def axis (U : Q3) (x y : ℚ) := U (x+y) (x-y) (x-y)

theorem axis_left (u : Total U) (w : ∀ x y, U x y y = U y x x) (x y : ℚ) :
    axis U (-x) y = axis U x y := by
  rw [axis,axis,show -x+y= -(x-y) by ring,show -x-y= -(x+y) by ring,
    u.fst,u.snd,u.trd,w]

theorem axis_swap (u : Total U) (x y : ℚ) : axis U x y = axis U y x := by
  rw [axis,axis,add_comm x y,show x-y= -(y-x) by ring,u.snd,u.trd]

theorem read_axis (u : Total U) (p : PlaneForm R U) (x y : ℚ) :
    R x y (-(x+y)) 0 = axis U x (x+y) - axis U y (x+y) := by
  rw [p x (-(x+y)) y 0 (by ring),axis,axis,
    show x+ -(x+y)= -y by ring,show x- -(x+y)=x+(x+y) by ring,
    show y- -(x+y)=y+(x+y) by ring,
    show x-(x+y)= -y by ring,show y-(x+y)= -x by ring]
  simp only [sub_zero,add_zero,u.fst,u.snd,u.trd]
  rw [u.exch y (x+(x+y)),u.last x x,u.exch x (y+(x+y))]

theorem determine_axis (u : Total U) (w : ∀ x y, U x y y = U y x x)
    (v : H d U) (z : ∀ x, U x x x = 0) (p : PlaneForm R U) :
    (∀ x y, R x y (-(x+y)) 0 = 0) ↔ (∀ x y, U x y y = 0) := by
  constructor
  · intro a
    have e : H d (fun x y _ => axis U x y) :=
      v.comp (H.xx.add H.yy) (H.xx.sub H.yy) (H.xx.sub H.yy)
    have per (x y t : ℚ) : (fun x y (_ : ℚ) => axis U x y) (x+y) y t =
        (fun x y (_ : ℚ) => axis U x y) x y t := by
      have h := a (-x) (x+y)
      rw [read_axis u p,show -x+(x+y)=y by ring,axis_left u w] at h
      exact (sub_eq_zero.mp h).symm
    have g (x y : ℚ) : axis U x y = 0 := by
      have h : axis U x y = axis U 0 y := e.period per x y 0
      rw [h,axis_swap u,axis,add_zero,sub_zero,z]
    intro x y
    have k := g ((x+y)/2) ((x-y)/2)
    rw [axis,show (x+y)/2 + (x-y)/2=x by ring,show (x+y)/2-(x-y)/2=y by ring] at k
    exact k
  intro h x y
  rw [read_axis u p,axis,axis,h,h,sub_self]

#print axioms TasakaFour.Column.Square.determine_axis
end
end TasakaFour.Column.Square
