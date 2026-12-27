import FourPlaneEquivalence

/-!
# A maximum in the commutator equation

This boundary equation holds also when the maximum is attained in
several places.  The left side uses a pair of brackets in the words
of the original column.  The right side uses only the Lie values.
-/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {m : ℕ}

def boundary (f : Tensor) (m x : ℕ) : Slice := fun i j => both f i j x m

section
variable (e : Equation n f) (b : Box n m f) (w : PairZero f)
include e b w

theorem head_shear (x a t : ℕ) :
    two (diffL f m x) a t =
      lowerSum (fun i j => shear (face f m) i j t - face f m i j t) a x := by
  have p : Jacobi (face f m) := bracket_jac _ _
  rw [head_sum e b]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [middle_sum e b w,middle_sum e b w,shear_diff p]
  unfold level
  ring

theorem boundary_curve (a t x : ℕ) :
    wedge (boundary f m x) a t = curvature (face f m) a t x := by
  have p : Jacobi (face f m) := bracket_jac _ _
  have r : boundary f m x =
      fun i j => -(diffL f m x i j - diffL f m x j i) := by
    funext i j
    rw [boundary,both_swap w]
    unfold both diffL
    ring
  have v := wedge_two (diffL f m x) a t
  rw [head_shear e b w,head_shear e b w,curvature_eq p] at v
  rw [r]
  simp only [wedge,lowerSum,mul_neg,sum_neg_distrib] at v ⊢
  linear_combination -v

end

#print axioms TasakaFour.Column.Curvature.head_shear
#print axioms TasakaFour.Column.Curvature.boundary_curve
end
end TasakaFour.Column.Curvature

namespace TasakaFour.Column.Series
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery
variable {s n r k : ℕ} {P U : Triple.Form}
variable {f : Tensor} {m : ℕ}

theorem boundary_plane (e : Equation n f) (b : Box n m f) (w : PairZero f)
    (r a : ℕ) (x y : ℚ) :
    wheel (r+1) (boundary f m a) x y (x+y) =
      triPower (rotateThree (face f m) a) r x y (x+y) := by
  have p : Jacobi (face f m) := bracket_jac _ _
  have h (i j : ℕ) : boundary f m a i j = -boundary f m a j i :=
    both_first _ _ _ _ _
  exact sub_eq_zero.mp (((wedge_lift h (r+1)).sub (curvature_lift p r a)).zero
    (fun i j _ => sub_eq_zero.mpr (boundary_curve e b w i j a)) x y)

#print axioms TasakaFour.Column.Series.boundary_plane
end
end TasakaFour.Column.Series
