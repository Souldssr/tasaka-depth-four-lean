import BrownInjection
import BrownSqueeze
import BrownDepth

/- No mathematical input hypotheses. The rank is over ℚ, and all weights
   2*n+9, n ≥ 0, are covered by a single theorem. -/
namespace BrownThree
noncomputable section
open LinearMap Module

theorem ordinary_results (n : ℕ) : OrdinaryResults n :=
  ordinary_of_injective (bracket_injective n)

theorem period_dimension (n : ℕ) : finrank ℚ (vp n) = countOS n :=
  (ordinary_results n).period_dimension

theorem bracket_exact (n : ℕ) : inner n = range (bracket n) :=
  (ordinary_results n).bracket_exact

theorem depth_three_kernel (n : ℕ) :
    ker (brownC n).vecMulLinear = vp n ⊔ pv n ∧ Disjoint (vp n) (pv n) :=
  brown_period_kernel (ordinary_results n)

theorem depth_three_rank (n : ℕ) :
    (brownC n).rank + 2 * countOS n = (n+2).choose 2 :=
  brown_formula (ordinary_results n)

theorem depth_three_rank_explicit (n : ℕ) :
    (brownC n).rank + 2 * (∑ b ∈ Finset.range (n+1), ∑ c ∈ Finset.range (n+1),
      if 2*b + 3*c + 3 ≤ n then 1 else 0) = (n+2).choose 2 :=
  depth_three_rank n

theorem depth_three_original (n : ℕ) :
    (C₃ (2*n+9)).rank + 2 * countOS n = (n+2).choose 2 := by
  rw [C₃_rank,depth_three_rank]

/-- Brown's matrix rank conjecture in depth three, as a power series
    for the literal odd-index matrix, including the empty weights. -/
theorem brown_conjecture_depth_three :
    rankSeries = oddSeries^3 - 2 * oddSeries * cuspSeries :=
  generating_of_ranks depth_three_rank

open PowerSeries in
theorem brown_conjecture_explicit :
    (PowerSeries.mk (fun N => ((C₃ N).rank : ℚ)) : ℚ⟦X⟧) =
      (X^3 * (1-X^2)⁻¹)^3 -
      2 * (X^3 * (1-X^2)⁻¹) * (X^12 * (1-X^4)⁻¹ * (1-X^6)⁻¹) :=
  brown_conjecture_depth_three

/- Same identity when the entries are defined directly by coefficient
    extraction from the two Ihara insertions. -/
open PowerSeries in
theorem brown_ihara_coefficients :
    (PowerSeries.mk (fun N => ((coefficientMatrix N).rank : ℚ)) : ℚ⟦X⟧) =
      (X^3 * (1-X^2)⁻¹)^3 -
      2 * (X^3 * (1-X^2)⁻¹) * (X^12 * (1-X^4)⁻¹ * (1-X^6)⁻¹) := by
  simp only [coefficientMatrix_eq]
  exact brown_conjecture_explicit

/-- Rank at the weight 2*(n+3)+3, for the actual nested coefficient matrix (11.2). -/
theorem brown112_rank_explicit (n : ℕ) :
    (brown112 (n+3)).rank + 2 * (∑ b ∈ Finset.range (n+1), ∑ c ∈ Finset.range (n+1),
      if 2*b + 3*c + 3 ≤ n then 1 else 0) = (n+2).choose 2 := by
  rw [brown112_rank]
  exact depth_three_rank_explicit n

open PowerSeries in
/-- The weight series computed directly from (11.2) is the coefficient
    of depth three in 1/(1 - O(t)y + S(t)y²). The outer X stands for y. -/
theorem brown112_depth_three :
    X^3 * evenSeq (fun M => (brown112 M).rank) =
      coeff 3 (invOfUnit (1 - C (X^3 * (1-X^2)⁻¹ : ℚ⟦X⟧) * X +
        C (X^12 * (1-X^4)⁻¹ * (1-X^6)⁻¹ : ℚ⟦X⟧) * X^2) 1) := by
  rw [brown112_series]
  exact brown_conjecture_depth_three.trans (depth_three_coeff oddSeries cuspSeries).symm

end
end BrownThree
