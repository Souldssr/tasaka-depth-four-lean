import FourLayerProfile

/-! At (1,2), one term already dominates the other side once q reaches five. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

namespace Layer
variable {k n a b i : ℕ}

theorem uneven (o : Odd q) (b : j ≤ 1) :
    270*6^q*5^j + 250*30^q*13^j ≠ 512*24^q*10^j := by
  rcases lt_or_ge q 5 with v|v
  · obtain ⟨n,rfl⟩ := o
    have : n ≤ 1 := by omega
    interval_cases n <;> interval_cases j <;> decide
  have h : 512*24^q < 250*30^q := by
    clear o
    induction q, v using Nat.le_induction with
    | base => decide
    | succ q _ ih =>
      rw [pow_succ,pow_succ 30,← mul_assoc,← mul_assoc]
      exact (Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 24)).trans_le
        (Nat.mul_le_mul_left _ (by decide : 24 ≤ 30))
  have w := (Nat.mul_lt_mul_of_pos_right h (show 0 < 10^j by positivity)).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 10 ≤ 13) j))
  omega

theorem profile_fail (h : Odd q) (b : j ≤ 1) :
    10*profile q j 1 2 + 2*profile q j 2 3 - profile q j 1 3 ≠ 0 := by
  have a (x y z : ℂ) :
      x^q * y^(q+3) * z^j = y^3 * (x*y)^q * z^j := by rw [pow_add,mul_pow]; ring
  apply sub_ne_zero.mpr
  have u : (270:ℂ)*6^q*5^j + 250*30^q*13^j ≠ 512*24^q*10^j := by
    exact_mod_cast uneven h b
  unfold profile
  rw [a,a,a]
  norm_num
  intro v
  apply u
  linear_combination v

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.uneven
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.profile_fail
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
