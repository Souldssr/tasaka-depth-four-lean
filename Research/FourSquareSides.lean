import FourSquarePower

/-! # Splitting off the three sides of a triangular sum -/
namespace TasakaFour.Column.Square
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series
variable {n b r a i j k l : ℕ} {F G : Tensor} {P : Triple.Form}

def pile (d : ℕ) (P : Triple.Form) :=
  ∑ i ∈ range (d+1), ∑ j ∈ range (d-i+1), P i j (d-i-j)

theorem pile_cycle (d : ℕ) (P : Triple.Form) :
    pile d P = pile d (fun i j k => P k i j) := by
  rw [pile,pile,sum_triangle]
  apply sum_congr rfl
  intro i hi
  conv_lhs => rw [← sum_range_reflect _ (d-i+1)]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hi
  have := mem_range.mp hj
  rw [Nat.add_sub_cancel,show d-(d-i-j)-i=j by omega]

theorem pile_step (d : ℕ) (P : Triple.Form) :
    pile (d+1) P = (∑ i ∈ range (d+2), P 0 i (d+1-i)) +
      pile d (fun i j k => P (i+1) j k) := by
  rw [pile,sum_range_succ',pile,add_comm]
  simp only [Nat.sub_zero,Nat.succ_sub_succ_eq_sub]

theorem pile_cut (P : Triple.Form) (h : ∀ i, P 0 0 i = 0)
    (g : ∀ i, P 0 i 0 = 0) (k : ∀ i, P i 0 0 = 0) (d : ℕ) :
    pile (d+3) P =
      (∑ j ∈ range (d+2), P 0 (j+1) (d+1-j+1)) +
      (∑ j ∈ range (d+2), P (d+1-j+1) 0 (j+1)) +
      (∑ j ∈ range (d+2), P (j+1) (d+1-j+1) 0) +
      pile d (fun i j k => P (i+1) (j+1) (k+1)) := by
  rw [pile_step,pile_cycle,pile_step,pile_cycle,pile_step,pile_cycle]
  have t : (∑ i ∈ range (d+2+2), P 0 i (d+2+1-i)) =
      ∑ i ∈ range (d+2), P 0 (i+1) (d+1-i+1) := by
    rw [sum_range_succ,Nat.sub_self,g,add_zero,sum_range_succ',h,add_zero]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show d+2+1-(i+1)=d+1-i+1 by omega]
  have u : (∑ i ∈ range (d+1+2), P (d+1+1-i+1) 0 i) =
      ∑ i ∈ range (d+2), P (d+1-i+1) 0 (i+1) := by
    rw [sum_range_succ',k,add_zero]
    simp only [Nat.succ_sub_succ_eq_sub]
  rw [t,u]
  ring

#print axioms TasakaFour.Column.Square.pile_cut
end
end TasakaFour.Column.Square
