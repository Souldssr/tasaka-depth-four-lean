import FourCrownMiddle
import FourCrownTen
import FourCrownSphere

/-! Elimination through homogeneous degree twenty and the resulting
strict one-tenth estimate for every remaining degree. -/
namespace TasakaFour.EvenRows.Graph
noncomputable section
open Finset BrownThree Slots
variable {n : ℕ} {v : Rows n}

open EdgeOrder EdgeOrder.Probe

theorem noResidue_ten {k : ℕ} (l : k ≤ 10) : NoResidue k := by
  by_cases e : k ≤ 5
  · exact noResidue_small e
  have u : 6 ≤ k := by omega
  intro g b h
  interval_cases k
  · exact D6.kill b h
  · exact D7.kill b h
  · exact D8.kill b h
  · exact D9.kill b h
  · exact D10.kill b h

theorem parts_through_twenty {g : Tri} (h : Residue g) {k : ℕ} (l : k ≤ 10) :
    part (2*k) g = 0 := noResidue_ten l _ (part_grade h _) (part_residue h _)

theorem double_of_eleven (h : ∀ k, 11 ≤ k → NoResidue k) (n : ℕ) : DoubleTest n := by
  apply double_of_high _ n
  intro k _
  rcases Nat.lt_or_ge k 11 with l|l
  · exact noResidue_ten (by omega)
  exact h k l

theorem rate_tenth {k : ℕ} (l : 11 ≤ k) : rate k < 1/10 := by
  have a := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 39/46) (by norm_num) l
  have b := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 30/46) (by norm_num) l
  unfold rate
  linarith only [a,b]

#print axioms TasakaFour.EvenRows.Graph.noResidue_ten
#print axioms TasakaFour.EvenRows.Graph.parts_through_twenty
#print axioms TasakaFour.EvenRows.Graph.double_of_eleven
#print axioms TasakaFour.EvenRows.Graph.rate_tenth
end
end TasakaFour.EvenRows.Graph
