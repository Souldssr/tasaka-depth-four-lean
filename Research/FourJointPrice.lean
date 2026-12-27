import FourHeadPrice
import FourFaceShort

/-! # Summing the two bounds on the shared data -/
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

private theorem short_sum (n k : ℕ) :
    20*(∑ i ∈ range (k+1), (10*i-3*n)) ≤ (10*k+5-3*n)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    by_cases a : 10*k+5≤3*n
    · rw [Nat.sub_eq_zero_of_le a] at ih
      rcases le_or_gt (10*(k+1)) (3*n) with e|e
      · rw [Nat.sub_eq_zero_of_le e,add_zero]
        exact ih.trans (by simp)
      let x := 10*(k+1)-3*n
      have z : 10*(k+1)+5-3*n=x+5 := by unfold x; omega
      rw [z]
      have t : 10*x ≤ x^2+25 := by nlinarith [sq_nonneg ((x : ℤ)-5)]
      nlinarith only [ih,t]
    let x := 10*k+5-3*n
    rw [show 10*(k+1)-3*n=x+5 by unfold x; omega,
      show 10*(k+1)+5-3*n=x+10 by unfold x; omega]
    change 20*_ ≤ x^2 at ih
    nlinarith only [ih]

private theorem short_total (hn : 144≤n) (h : 12*k≤5*n) :
    72000*(∑ i ∈ range (k+1), blockPrice n i) ≤ n*(7*n+30)^2 := by
  have a : 100*(∑ i ∈ range (k+1), blockPrice n i) ≤
      n*(∑ i ∈ range (k+1), (10*i-3*n)) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    rw [blockPrice,mul_max_of_nonneg _ _ (Nat.zero_le _)]
    exact max_le (head_short hn (by omega)) (bill_short hn (by omega))
  have b : 6*(10*k+5-3*n) ≤ 7*n+30 := by omega
  nlinarith only [a,Nat.mul_le_mul_left n (short_sum n k),
    Nat.mul_le_mul_left n (Nat.mul_self_le_mul_self b)]

private theorem long_sum (r : ℕ) :
    6*(∑ i ∈ range r, (i^2+4*i+102)) = 2*r^3+9*r^2+601*r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,mul_add,ih]
    ring

private theorem long_total (e : k+r=n) :
    120*(∑ i ∈ range r, blockPrice n (k+1+i)) ≤ 2*r^3+9*r^2+601*r := by
  have a : 20*(∑ i ∈ range r, blockPrice n (k+1+i)) ≤
      ∑ i ∈ range r, (i^2+4*i+102) := by
    rw [Finset.mul_sum,← sum_range_reflect (fun i => i^2+4*i+102) r]
    apply sum_le_sum
    intro i _
    rw [show r-1-i=n-(k+1+i) by omega,blockPrice,mul_max_of_nonneg _ _ (Nat.zero_le _)]
    exact max_le ((head_full _ _).trans (by omega)) (full_bill _ _)
  nlinarith only [a,long_sum r]

theorem upper (hn : 144≤n) :
    10368000*jointPrice n ≤
      144*n*(7*n+30)^2+50*(2*(7*n+12)^3+108*(7*n+12)^2+86544*(7*n+12)) := by
  let k := 5*n/12
  let r := n-k
  have e : k+r=n := by unfold r k; omega
  have v : 12*k≤5*n := by unfold k; omega
  have a : 12*r≤7*n+12 := by unfold r k; omega
  unfold jointPrice
  rw [show n+1=k+1+r by omega,sum_range_add]
  nlinarith only [short_total hn v,long_total e,a,Nat.pow_le_pow_left a 2,Nat.pow_le_pow_left a 3]

#print axioms TasakaFour.Column.Curvature.JointCost.upper
end JointCost
end
end TasakaFour.Column.Curvature
