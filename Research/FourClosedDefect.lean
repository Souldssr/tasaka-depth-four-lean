import FourClosedCross

/-! # Exact defect formula for the symmetric and antisymmetric parts -/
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
open LinearMap

theorem closed_sum (n : ℕ) :
    crossRank n + finrank ℚ (closedSpace n) + finrank ℚ (flatSpace n) =
    finrank ℚ (ker (Z n).mulVecLin) := by
  rw [cross_balance,bracketImage,flatSpace,← restrict_nullity,finrank_range_add_finrank_ker]

theorem cross_upper (n : ℕ) :
    crossRank n + Fintype.card (Grid n) ≤ finrank ℚ (lieRelations n) := by
  have := closed_balance n
  have := closed_sum n
  have := (pair_dimensions n).1
  have := dim_lieRelations n
  omega

theorem closed_defect (n : ℕ) :
    finrank ℚ (closedSpace n) - Fintype.card (Grid n) =
    (finrank ℚ (lieRelations n) - (crossRank n + Fintype.card (Grid n))) +
    (finrank ℚ (ker (Z n).mulVecLin) - countOOS n) := by
  have := closed_sum n
  have := (pair_dimensions n).1
  have := dim_lieRelations n
  have := cross_upper n
  have t := upper_bound n
  have h := finrank_range_add_finrank_ker (Z n).mulVecLin
  rw [finrank_pi,card_Quad] at h
  rw [Matrix.rank] at t
  omega

theorem iso_iff_closed (n : ℕ) :
    TasakaSpec.IsomorphismAt (2*n+12) ↔
      finrank ℚ (closedSpace n) + crossRank n ≤ finrank ℚ (lieRelations n) := by
  rw [iso_iff_bracketImage,add_comm,cross_balance]

#print axioms TasakaFour.Column.Curvature.closed_sum
#print axioms TasakaFour.Column.Curvature.cross_upper
#print axioms TasakaFour.Column.Curvature.closed_defect
#print axioms TasakaFour.Column.Curvature.iso_iff_closed
end
end TasakaFour.Column.Curvature
