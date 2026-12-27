import FourFacePrice

/-! # Both endpoint tests near the first admissible position -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {A B C D m d r k : ℕ}
namespace JointCost

private theorem short_three (hn : 144≤n) (h : 12*m≤5*n) (v : 3*n≤10*m) :
    2940*bill 3 n m + 4*(10*m-3*n)^2 ≤ 28*n*(10*m-3*n) := by
  let x := 10*m-3*n
  let a := startR n m
  let b := stopR 3 n m
  have w : x≤2*n := by unfold x; omega
  change 2940*(rowSize b-rowSize a) + 4*x^2 ≤ 28*n*x
  rcases le_or_gt b a with e|e
  · have l : rowSize b ≤ rowSize a := sum_le_sum_of_subset (range_mono e)
    rw [Nat.sub_eq_zero_of_le l]
    nlinarith only [Nat.mul_le_mul_right x w,Nat.zero_le (n*x)]
  have p : 7*(b-a)+11 ≤ x := by dsimp [a,b,x,startR,stopR] at e ⊢; omega
  have u : 35*(b+a+8)+9*x ≤ 28*n+365 := by dsimp [a,b,x,startR,stopR] at e ⊢; omega
  have t : x-11+11=x := by omega
  have y : 28*n+365-9*x+9*x=28*n+365 := by omega
  have l := Nat.mul_le_mul (show 7*(b-a)≤x-11 by omega)
    (show 35*(b+a+8) ≤ 28*n+365-9*x by omega)
  have z : 94*x ≤ x^2+2209 := by nlinarith [sq_nonneg ((x : ℤ)-47)]
  nlinarith only [row_diff e.le,l,congrArg (fun r => r*(28*n+365-9*x)) t,
    congrArg (fun r => r*x) y,y,z,hn,Nat.zero_le x]

private theorem short_nine (hn : 144≤n) (h : 12*m≤5*n) :
    1500*bill 9 n (m+1) ≤ (10*m-3*n)^2 := by
  let a := startR n (m+1)
  let b := stopR 9 n (m+1)
  change 1500*(rowSize b-rowSize a) ≤ _
  rcases le_or_gt b a with e|e
  · have l : rowSize b ≤ rowSize a := sum_le_sum_of_subset (range_mono e)
    rw [Nat.sub_eq_zero_of_le l, mul_zero]
    exact Nat.zero_le _
  have p : 78*(b-a) ≤ n+30 := by dsimp [a,b,startR,stopR] at e ⊢; omega
  have u : 13*(b+a+8) ≤ 5*n+109 := by dsimp [a,b,startR,stopR] at e ⊢; omega
  have t : n ≤ 10*m-3*n := by dsimp [a,b,startR,stopR] at e; omega
  nlinarith only [row_diff e.le,Nat.mul_le_mul p u,Nat.mul_self_le_mul_self t,
    Nat.mul_le_mul_left n hn,hn,Nat.zero_le (rowSize b-rowSize a)]

theorem bill_short (hn : 144≤n) (h : 12*m≤5*n) :
    100*(bill 3 n m + bill 9 n (m+1)) ≤ n*(10*m-3*n) := by
  rcases le_or_gt (3*n) (10*m) with v|v
  · nlinarith only [short_three hn h v,short_nine hn h,Nat.zero_le (bill 9 n (m+1)),
      Nat.zero_le (bill 3 n m)]
  have e : stopR 3 n m ≤ startR n m := by unfold stopR startR; omega
  have p : stopR 9 n (m+1) ≤ startR n (m+1) := by unfold stopR startR; omega
  have a : rowSize (stopR 3 n m) ≤ rowSize (startR n m) := sum_le_sum_of_subset (range_mono e)
  have b : rowSize (stopR 9 n (m+1)) ≤ rowSize (startR n (m+1)) := sum_le_sum_of_subset (range_mono p)
  simp only [bill,Nat.sub_eq_zero_of_le a,Nat.sub_eq_zero_of_le b,add_zero,mul_zero,zero_le]

#print axioms TasakaFour.Column.Curvature.JointCost.bill_short
end JointCost
end
end TasakaFour.Column.Curvature
