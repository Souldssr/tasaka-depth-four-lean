import BrownWeights
import BrownSeries

/- The rank series of the actual odd-index matrix in all weights. -/
namespace BrownThree
noncomputable section
open PowerSeries

def rankSeries : ℚ⟦X⟧ := PowerSeries.mk fun N => ((C₃ N).rank : ℚ)
def oddSeries : ℚ⟦X⟧ := X^3 * (1-X^2)⁻¹
def cuspSeries : ℚ⟦X⟧ := X^12 * (1-X^4)⁻¹ * (1-X^6)⁻¹

theorem rankSeries_eq : rankSeries = X^9 * evenSeq (fun n => (brownC n).rank) := by
  apply PowerSeries.ext
  intro N
  rw [rankSeries,coeff_mk,coeff_X_pow_mul',evenSeq_coeff]
  by_cases h : 9 ≤ N
  · rw [ite_eq_left h]
    by_cases e : (N-9)%2 = 0
    · rw [ite_eq_left e,← C₃_rank,show 2*((N-9)/2)+9=N by omega]
    · rw [ite_eq_right e,C₃_empty N (by omega),Nat.cast_zero]
  · rw [ite_eq_right h,C₃_empty N (by omega),Nat.cast_zero]

theorem generating_of_ranks
    (h : ∀ n : ℕ, (brownC n).rank + 2 * countOS n = (n+2).choose 2) :
    rankSeries = oddSeries^3 - 2 * oddSeries * cuspSeries := by
  let r (n : ℕ) := (brownC n).rank
  have eq : (fun n => (n+2).choose 2) = (fun n => r n + (countOS n + countOS n)) := by
    funext n
    rw [← h,two_mul]
  have t := evenSeq_triples
  rw [eq,evenSeq_add,evenSeq_add,evenSeq_OS] at t
  rw [rankSeries_eq,oddSeries,cuspSeries]
  change X^9 * evenSeq r = _
  linear_combination X^9 * t

end
end BrownThree
