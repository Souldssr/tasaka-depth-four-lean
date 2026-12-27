import FourWordRotation

/-! # The two commutators use the same alternating triple -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}

def spin (F : Tensor) (x y : ℕ) : Slice := fun a b =>
  curvature (fun i j k => F i j k b) x y a

theorem curvature_eq (p : Jacobi P) (x y a : ℕ) :
    lowerSum (fun i j => shear P i j y - P i j y) x a -
    lowerSum (fun i j => shear P i j x - P i j x) y a = -curvature P x y a := by
  simp only [shear_diff p]
  exact adjust_comm p x y a

theorem split_iff_curve (p : Jacobi P) :
    Split (fun i j k => shear P i j k - P i j k) ↔
    ∀ x y a, curvature P x y a = 0 := by
  constructor
  · intro h x y a
    have e := curvature_eq p x y a
    rw [h.commute,sub_self] at e
    exact neg_eq_zero.mp e.symm
  intro h
  constructor
  · intro i j k
    simp only [shear_diff p]
    ring
  intro x a y
  apply sub_eq_zero.mp
  rw [curvature_eq p,h,neg_zero]

theorem tri_curve (p : TriJac s P) (x y a : ℕ) : curvature P x y a = 0 := by
  have j : Jacobi P := ⟨p.skew,p.jac⟩
  apply (split_iff_curve j).mp _ x y a
  have h (i j' k : ℕ) : shear P i j' k - P i j' k = 0 :=
    (shear_diff j i j' k).trans (sub_eq_zero.mpr (p.move _ _ _))
  constructor
  · intro i j k
    rw [h,h,neg_zero]
  intro b c d
  simp only [lowerSum,h,mul_zero,sum_const_zero]

namespace Potential
variable (h : Potential G)
include h

theorem inter_value (x y a b : ℕ) :
    inter G x y a b = -spin (delta G) x y a b := by
  rw [h.comm_inter]
  have e := curvature_eq (h.jac b) x y a
  simpa only [first,h.last _ _ b y,h.last _ _ b x,spin] using e

theorem along_value (x y a b : ℕ) :
    along G x y a b = -spin (first (delta G)) x y a b := by
  rw [h.comm_along]
  exact curvature_eq (h.first_jac b) x y a

theorem side_value (x y a b : ℕ) : side (delta G) x y a b =
    spin (delta G) x y a b - spin (first (delta G)) x y a b -
      spin (first (delta G)) x y b a := by
  rw [h.side_split,h.along_value,h.along_value,h.inter_value]
  ring

end Potential

theorem spin_side (h : ∀ i j k d, F i j k d = F i j d k)
    (p : ∀ d, Jacobi (fun i j k => F i j k d)) (x y a b : ℕ) :
    side F x y a b = spin F x y a b - spin (first F) x y a b - spin (first F) x y b a := by
  simpa only [restore h p] using (normalized h).side_value x y a b

#print axioms TasakaFour.Column.Curvature.tri_curve
#print axioms TasakaFour.Column.Curvature.split_iff_curve
#print axioms TasakaFour.Column.Curvature.spin_side
end
end TasakaFour.Column.Curvature
