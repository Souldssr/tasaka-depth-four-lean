import FourWordSystem

/-!
# Alternating triple for the commutator of two binary actions

Reflecting the first summation reverses one of the two shifts.
The third alternating letter is then fixed by the other two.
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

def rotateThree (P : Triple.Form) (a i j k : ℕ) :=
  P i j (a+k+1) + P j k (a+i+1) + P k i (a+j+1)

def curvature (P : Triple.Form) (x y a : ℕ) :=
  ∑ i ∈ range x, ∑ j ∈ range y,
    bin x i * bin y j * rotateThree P a i j (x+y-i-j-1)

def adjust (P : Triple.Form) (x y a : ℕ) :=
  lowerSum (fun i t =>
    lowerSum (fun j k => P j k i) y t - lowerSum (fun j k => P j k t) y i) x a

theorem adjust_shift (P : Triple.Form) (x y a : ℕ) :
    adjust P x y a =
      ∑ i ∈ range x, ∑ j ∈ range y, bin x i * bin y j *
        (P j (a+(x+y-i-j-1)+1) i - P j (x+y-i-j-1) (a+i+1)) := by
  simp only [adjust,lowerSum,mul_sub,sum_sub_distrib,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hi
    have := mem_range.mp hj
    rw [show y+(x+a-i)-j=a+(x+y-i-j-1)+1 by omega,mul_assoc]
  conv_lhs => rw [← sum_range_reflect _ x]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  rw [bin_rev _ _ h,show x+a-(x-1-i)=a+i+1 by omega,
    show y+(x-1-i)-j=x+y-i-j-1 by omega,mul_assoc]

theorem adjust_comm (p : Jacobi P) (x y a : ℕ) :
    adjust P x y a - adjust P y x a = -curvature P x y a := by
  rw [adjust_shift,adjust_shift,sum_comm (s:=range y) (t:=range x),← sum_sub_distrib,
    curvature,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib,← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  rw [show y+x-j-i-1=x+y-i-j-1 by omega,mul_comm (bin y j),← mul_sub,← mul_neg]
  let k := x+y-i-j-1
  congr 1
  unfold rotateThree
  linear_combination p.cycle i j (a+k+1) - p.swap (a+k+1) i j + p.swap i k (a+j+1)

theorem shear_diff (p : Jacobi P) (x y a : ℕ) :
    shear P x y a - P x y a =
      lowerSum (fun i j => P i j x) a y - lowerSum (fun i j => P i j y) a x := by
  have h (i j t : ℕ) : P i j t / 2 - P j i t / 2 = P i j t := by
    rw [p.swap j i]
    ring
  rw [p.formula a x y (fun i j => P i j y / 2) (fun i j => P i j x / 2)
    (fun _ _ => h _ _ _) (fun _ _ => h _ _ _),neg_jump,neg_jump]
  simp only [h]
  ring

#print axioms TasakaFour.Column.Curvature.adjust_comm
#print axioms TasakaFour.Column.Curvature.shear_diff
end
end TasakaFour.Column.Curvature
