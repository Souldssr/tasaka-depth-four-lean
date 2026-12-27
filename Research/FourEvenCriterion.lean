import FourEvenRecover
import FourEvenTrim
import FourIsoCriterion

/-!
# An equivalent depth-four test without a restriction to positive powers

After extending the boundary, one may work directly with the average
of the eight sign choices on the original primitive Ihara action.
-/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
variable {n : ℕ}

theorem boundary (r : Rows n) (x y z : ℂ) :
    trim (fun a b c => mean (original r) a b c 0) x y z =
    form (C₄ n r) x x y z + form (C₄ n r) x y y z + form (C₄ n r) x y z z := by
  rw [← brown_extension]
  exact last_zero _ _ _ _

theorem positive (r : Rows n) :
    trimFour (mean (original r)) = form (C₄ n r) := by
  rw [← brown_extension]
  funext x y z w
  rw [trim_extend,trim_form]

theorem mean_iff (r : Rows n) : mean (original r) = 0 ↔ C₄ n r = 0 := by
  rw [← brown_extension,extend_inj]

def SignTest (n : ℕ) : Prop :=
  ∀ r : Rows n, Primitive r → mean (original r) = 0 → r ∈ relations n

theorem sign_iff (n : ℕ) : SignTest n ↔ PrimitiveTest n := by
  simp only [SignTest,PrimitiveTest,mean_iff]

theorem iso_iff_sign (n : ℕ) :
    TasakaSpec.IsomorphismAt (2*n+12) ↔ SignTest n := by
  rw [TasakaSpec.iso_iff_brown,brown_iff_primitive,sign_iff]

theorem global_iff_sign : TasakaSpec.LinearClaim ↔ ∀ n, SignTest n := by
  simp only [TasakaSpec.linear_iff,TasakaSpec.global_iff,sign_iff]

#print axioms TasakaFour.EvenRows.boundary
#print axioms TasakaFour.EvenRows.positive
#print axioms TasakaFour.EvenRows.mean_iff
#print axioms TasakaFour.EvenRows.iso_iff_sign
#print axioms TasakaFour.EvenRows.global_iff_sign
end
end TasakaFour.EvenRows
