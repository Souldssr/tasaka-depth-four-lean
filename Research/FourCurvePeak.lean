import FourInteriorMoments
import FourTriQuarter

/-! # The top face of the curvature equation is a scaled period -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {A B C D m d r k : ℕ}

theorem peak_sum (p : Jacobi P) (z : ∀ i j k, m+1<k → P i j k = 0)
    (x y : ℕ) :
    curvature P (x+1) (y+1) m =
     bin (x+1) x * lowerSum (level P (m+1)) (y+1) x -
     bin (y+1) y * lowerSum (level P (m+1)) (x+1) y := by
  have row (x y : ℕ) :
      (∑ i ∈ range (x+1), ∑ j ∈ range (y+1), bin (x+1) i * bin (y+1) j *
        P j (x+1+(y+1)-i-j-1) (m+i+1)) =
      bin (x+1) x * lowerSum (level P (m+1)) (y+1) x := by
    rw [sum_eq_single 0]
    · have b : bin (x+1) 0 = bin (x+1) x := by
        simpa using (bin_rev (x+1) 0 (by omega)).symm
      rw [b,lowerSum,mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [level,show x+1+(y+1)-0-j-1=y+1+x-j by omega,Nat.add_zero,mul_assoc]
    · intro i _ v
      apply sum_eq_zero
      intro j _
      rw [z _ _ _ (by omega),mul_zero]
    simp
  rw [curvature,← row,← row,sum_comm (s:=range (y+1)) (t:=range (x+1)),
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hi
  have := mem_range.mp hj
  rw [rotateThree,z i j _ (by omega),p.swap _ i,
    show y+1+(x+1)-j-i-1=x+1+(y+1)-i-j-1 by omega]
  ring

theorem peak_period (p : Jacobi P) (c : ∀ x y a, curvature P x y a = 0)
    (z : ∀ i j k, m+1<k → P i j k = 0) (x y : ℕ) :
    bin (x+1) x * lowerSum (level P (m+1)) (y+1) x =
    bin (y+1) y * lowerSum (level P (m+1)) (x+1) y := by
  apply sub_eq_zero.mp
  rw [← peak_sum p z,c]

theorem peak_distinct (p : Jacobi P) (c : ∀ x y a, curvature P x y a = 0)
    (z : ∀ i j k, m+1<k → P i j k = 0)
    (o : ∀ i j, wedge (level P (m+1)) i j = 0) (x y : ℕ) : P x y (m+1) = 0 :=
  separate_periods (g:=level P (m+1)) (fun i j => p.swap i j _) o (peak_period p c z) x y

#print axioms TasakaFour.Column.Curvature.peak_period
#print axioms TasakaFour.Column.Curvature.peak_distinct
end
end TasakaFour.Column.Curvature
