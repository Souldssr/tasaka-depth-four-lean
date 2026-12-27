import FourJointRead

/-! # A six-step lower bound with the exact quadratic term -/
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

private def extra (n : ℕ) :=
  (∑ i ∈ range (n+1), width i) + width (n+1) + width (n+3)

private theorem six (n : ℕ) :
    Fintype.card (Grid (n+6)) = Fintype.card (Grid n) + extra n := by
  rw [grid_card,grid_card,show n+6+1=6+(n+1) by omega,sum_range_add]
  have a : (∑ i ∈ range 6, periodsAt i * width (n+6-i)) = width (n+1)+width (n+3) := by
    simp only [sum_range_succ,sum_range_zero,period_formula]
    norm_num
    omega
  have b (i : ℕ) : periodsAt (6+i)*width (n+6-(6+i)) =
      periodsAt i*width (n-i)+width (n-i) := by
    rw [show n+6-(6+i)=n-i by omega,show periodsAt (6+i)=periodsAt i+1 by
      rw [period_formula,period_formula]; omega,add_mul,one_mul]
  have c : (∑ i ∈ range (n+1), width (n-i)) = ∑ i ∈ range (n+1), width i := by
    simpa using sum_range_reflect width (n+1)
  simp only [a,b,sum_add_distrib,c,extra]
  omega

private theorem run (v : ℕ) :
    v/6+(v+1)/6+(v+2)/6+(v+3)/6+(v+4)/6+(v+5)/6=v := by
  induction v with
  | zero => decide
  | succ v ih =>
    have a : (v+1+5)/6=v/6+1 := by omega
    rw [a]
    change (v+1)/6+(v+2)/6+(v+3)/6+(v+4)/6+(v+5)/6+(v/6+1)=v+1
    rw [← add_assoc,add_comm _ (v/6)]
    simp only [← add_assoc,ih]

private theorem extra_step (h : 2 ≤ n) : extra (n+6) = extra n + (n+5) := by
  unfold extra
  rw [show n+6+1=n+1+6 by omega,sum_range_add]
  have b : (∑ i ∈ range 6, width (n+1+i)) =
      width (n+1) + width (n+1+1) + width (n+1+2) + width (n+1+3) + width (n+1+4) +
        width (n+1+5) := by simp only [sum_range_succ,sum_range_zero,zero_add,add_zero]
  have c : (∑ i ∈ range 6, width (n+1+i)) = n+3 := by
    rw [b]
    have u (i : ℕ) (v : 3 ≤ i) : width i = (i+2)/6 := ite_eq_right (by omega)
    rw [u (n+1) (by omega),u (n+1+1) (by omega),u (n+1+2) (by omega),
      u (n+1+3) (by omega),u (n+1+4) (by omega),u (n+1+5) (by omega)]
    exact run (n+3)
  rw [c]
  have u (i : ℕ) (v : 3 ≤ i) : width i = (i+2)/6 := ite_eq_right (by omega)
  have e : width (n+1+6)=width (n+1)+1 := by
    rw [u _ (by omega),u _ (by omega)]; omega
  have f : width (n+6+3)=width (n+3)+1 := by
    rw [u _ (by omega),u _ (by omega)]; omega
  rw [e,f]
  omega

private theorem extra_lower (hn : 2≤n) :
    18*n^2+72*n+648 ≤ 216*extra n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases a : n<8
    · interval_cases n <;> decide
    obtain ⟨v,rfl⟩ : ∃ v, n=v+6 := ⟨n-6,by omega⟩
    rw [extra_step (by omega)]
    nlinarith only [ih v (by omega) (by omega)]

theorem lower (n : ℕ) :
    n^3+90*n ≤ 216*Fintype.card (Grid n) + 3*n^2+216 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases a : n<8
    · rw [grid_card]
      interval_cases n <;> decide
    obtain ⟨v,rfl⟩ : ∃ v, n=v+6 := ⟨n-6,by omega⟩
    rw [six]
    nlinarith only [ih v (by omega),extra_lower (show 2≤v by omega)]

#print axioms TasakaFour.Column.Curvature.JointCost.lower
end JointCost
end
end TasakaFour.Column.Curvature
