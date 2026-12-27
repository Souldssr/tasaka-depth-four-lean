import FourJointRead

/-! # Upper and lower limits for the period data on one face -/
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

theorem os_formula (s : ℕ) : countOS s = (s^2+3)/12 := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases e : s<6
    · interval_cases s <;> decide
    obtain ⟨x,rfl⟩ : ∃ x, s=x+6 := ⟨s-6,by omega⟩
    rw [step_six,ih x (by omega)]
    rw [show (x+6)^2+3=x^2+3+12*(x+3) by ring]
    omega

theorem row_lower (s : ℕ) : s^2+8*s ≤ 12*rowSize s+4 := by
  rw [row_formula,os_formula]
  rcases s with _|_|s
  · decide
  · decide
  rw [show s+1+1-2=s by omega]
  have h : s^2+3 ≤ 12*((s^2+3)/12)+11 := by omega
  nlinarith only [h]

theorem row_diff (h : d ≤ r) :
    12*(rowSize r-rowSize d) ≤ (r-d)*(r+d+8)+11 := by
  by_cases a : rowSize r ≤ rowSize d
  · rw [Nat.sub_eq_zero_of_le a]; omega
  have b : (r-d)+d=r := by omega
  have c : (rowSize r-rowSize d)+rowSize d=rowSize r := by omega
  nlinarith only [row_upper r,row_lower d,congrArg (fun v => v*(r+d+8)) b,c]

theorem full_bill (n m : ℕ) :
    20*(bill 3 n m + bill 9 n (m+1)) ≤ (n-m)^2+4*(n-m)+102 := by
  let s := n-m
  let u := stopR 3 n m
  let v := stopR 9 n (m+1)
  have a : 7*u ≤ 4*s+3 := by unfold u s stopR; omega
  have b : 13*v ≤ 4*s+5 := by unfold v s stopR; omega
  have c : bill 3 n m ≤ rowSize u := Nat.sub_le _ _
  have e : bill 9 n (m+1) ≤ rowSize v := Nat.sub_le _ _
  have sq : 30*s ≤ s^2+225 := by nlinarith [sq_nonneg ((s : ℤ)-15)]
  change _ ≤ s^2+4*s+102
  nlinarith only [a,b, Nat.mul_self_le_mul_self a,Nat.mul_self_le_mul_self b,
    c,e,row_upper u,row_upper v,sq,Nat.zero_le s]

#print axioms TasakaFour.Column.Curvature.JointCost.row_diff
end JointCost
end
end TasakaFour.Column.Curvature
