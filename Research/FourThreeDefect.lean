import FourEndPeak

/-! # Reconstructing a depth-three column including its defect -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}

def threeDefect (P : Triple.Form) (x y a : ℕ) :=
  wedge (fun i j => shear P i j a) x y + curvature P x y a

def reconstruct (P : Triple.Form) (x y a : ℕ) : ℚ :=
  lowerSum (fun i j => P i j y - shear P i j y) a x -
    lowerSum (fun i j => shear P i j x) a y

theorem Jacobi.reconstruct_left (p : Jacobi P) (x y a : ℕ) :
    reconstruct P x y a - reconstruct P y x a = P x y a - shear P x y a := by
  have v := shear_diff p x y a
  simp only [reconstruct,lowerSum,mul_sub,sum_sub_distrib] at v ⊢
  linear_combination v

theorem Jacobi.reconstruct_right (p : Jacobi P) (x y a : ℕ) :
    reconstruct P a x y - reconstruct P a y x =
      -shear P x y a - threeDefect P x y a := by
  have v := curvature_eq p x y a
  simp only [reconstruct,threeDefect,wedge,lowerSum,mul_sub,sum_sub_distrib] at v ⊢
  linear_combination v

theorem Jacobi.reconstruct_comm (p : Jacobi P) (x y a : ℕ) :
    Triple.comm (reconstruct P) x y a = P x y a + threeDefect P x y a := by
  unfold Triple.comm Triple.cut
  linear_combination p.reconstruct_left x y a - p.reconstruct_right x y a

theorem Jacobi.reconstruct_full (p : Jacobi P) (z : ∀ x y a, threeDefect P x y a = 0) :
    Triple.Full (reconstruct P) := by
  intro a y x
  rw [neg_jump,neg_jump]
  have r (i j : ℕ) : reconstruct P x i j - reconstruct P x j i = -shear P i j x := by
    rw [p.reconstruct_right,z,sub_zero]
  simp only [p.reconstruct_left,r]
  unfold reconstruct
  simp only [lowerSum,mul_neg,sum_neg_distrib]
  ring

#print axioms TasakaFour.Column.Curvature.Jacobi.reconstruct_comm
#print axioms TasakaFour.Column.Curvature.Jacobi.reconstruct_full
end
end TasakaFour.Column.Curvature
