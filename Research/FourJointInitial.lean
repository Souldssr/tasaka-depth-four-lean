import FourFacePrice

/-! # Direct dimension comparison in the initial range -/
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

private def row (s : ℕ) := s+((s-2)^2+3)/12
private def fee (a n m : ℕ) := row (stopR a n m) - row (startR n m)

private def rows (s m : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => rows s m r + lengthAt s m r

private def cost (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => cost n m + max (rows (n-m) m ((n-m+3)/5)) (fee 3 n m + fee 9 n (m+1))

private def slots (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => slots n r + ((r+3*(r%2))/6)*width (n-r)

private theorem rows_eq (s m r : ℕ) : (∑ i ∈ range r, lengthAt s m i) = rows s m r := by
  induction r with
  | zero => simp [rows]
  | succ r ih => rw [sum_range_succ,ih,rows]

private theorem reduced (s m : ℕ) : headPrice s m = rows s m ((s+3)/5) := by
  rw [headPrice,← rows_eq]
  symm
  apply sum_subset (range_mono (by omega))
  intro i _ hi
  rw [mem_range] at hi
  unfold lengthAt headStart
  omega

private theorem fee_eq (a n m : ℕ) : bill a n m = fee a n m := by
  simp only [bill,row_formula,os_formula,fee,row]

private theorem cost_eq (n r : ℕ) :
    (∑ i ∈ range r, blockPrice n i) = cost n r := by
  induction r with
  | zero => simp [cost]
  | succ r ih => rw [sum_range_succ,ih,cost,blockPrice,reduced,fee_eq,fee_eq]

private theorem slots_eq (n r : ℕ) :
    (∑ i ∈ range r, periodsAt i * width (n-i)) = slots n r := by
  induction r with
  | zero => simp [slots]
  | succ r ih => rw [sum_range_succ,ih,slots,period_formula]

set_option maxHeartbeats 12000000 in
private theorem explicit (hn : 48 ≤ n) (lt : n < 144) :
    cost n (n+1) + 7 ≤ slots n (n+1) := by
  interval_cases n <;> decide +kernel

theorem initial_extra (hn : 48≤n) (lt : n<144) :
    jointPrice n + 7 ≤ Fintype.card (Grid n) := by
  rw [jointPrice,cost_eq,grid_card,slots_eq]
  exact explicit hn lt

theorem initial (hn : 48≤n) (lt : n<144) :
    jointPrice n + 1 ≤ Fintype.card (Grid n) :=
  le_trans (by omega) (initial_extra hn lt)

#print axioms TasakaFour.Column.Curvature.JointCost.initial_extra
#print axioms TasakaFour.Column.Curvature.JointCost.initial
end JointCost
end
end TasakaFour.Column.Curvature
