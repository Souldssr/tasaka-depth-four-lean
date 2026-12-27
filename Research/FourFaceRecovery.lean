import FourFaceAlternative

/-!
# Reconstruction of the four faces at a common upper bound

The difference when the mark moves from the first position to the
second is determined by a double bracket and a three-letter shear.
The remaining moves involve only the four-letter bracket.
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

def transit (f : Tensor) (m x i j : ℕ) : ℚ := f x m i j - f m x i j

def shiftCost (P : Triple.Form) (x y a : ℕ) : ℚ :=
  lowerSum (level P y) a x

def recovered (P B : Triple.Form) (x t a : ℕ) : ℚ :=
  lowerSum (B x) a t - lowerSum (fun i j => shear P i j t - P i j t) a x

theorem transit_skew (w : PairZero f) (m x i j : ℕ) :
    transit f m x i j - transit f m x j i = boundary f m x i j := by
  rw [boundary,both_swap w]
  unfold transit both
  ring

section
variable (e : Equation n f) (b : Box n m f) (w : PairZero f)
include e b w

theorem transit_eq (x t a : ℕ) :
    transit f m x t a = recovered (face f m) (boundary f m) x t a := by
  have k : (fun i j => diffL f m x i j - diffL f m x j i) =
      fun i j => -boundary f m x i j := by
    funext i j
    rw [← transit_skew w]
    unfold diffL transit
    ring
  rw [recovered,← head_shear e b w,two,neg_jump,k]
  simp only [lowerSum,mul_neg,sum_neg_distrib]
  unfold transit diffL
  ring

theorem third_eq (x y a : ℕ) :
    f x y m a = f m x y a + transit f m x y a + transit f m y x a -
      shiftCost (face f m) y x a := by
  have h := middle_sum e b w y x a
  unfold transit shiftCost
  unfold middleFace frontComm at h
  linear_combination h

theorem fourth_eq (x y z : ℕ) :
    f x y z m = f m x y z + transit f m x y z + transit f m y x z + transit f m z x y -
      shiftCost (face f m) y x z - shiftCost (face f m) z x y -
      shiftCost (face f m) z y x - outside f m z y x := by
  have h := middle_sum e b w z y x
  have v := third_eq e b w x y z
  have t := third_eq e b w x z y
  unfold middleFace frontComm at h
  unfold shiftCost transit at v t
  unfold shiftCost transit outside bracket backComm frontComm
  linear_combination h + v + t

end

#print axioms TasakaFour.Column.Curvature.transit_eq
#print axioms TasakaFour.Column.Curvature.third_eq
#print axioms TasakaFour.Column.Curvature.fourth_eq
end
end TasakaFour.Column.Curvature
