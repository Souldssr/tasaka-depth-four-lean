import FourJetFreedom

/-! A single mixed equality involving only A(1,2), thirteen other low entries, and two differences. All formulas are for the actual untruncated equation. -/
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

namespace Jet

variable {A : Coeff}

def rhs12 (n : ℕ) (A : Coeff) : ℂ :=
  -obstruction n (clear12 (trim A)) / factor n

theorem split12 (n : ℕ) (A : Coeff) :
    obstruction n (trim A) = obstruction n (clear12 (trim A)) + factor n * A 1 2 := by
  have u : amend (clear12 (trim A)) (A 1 2) = trim A := by
    funext i j
    by_cases h : i=1 ∧ j=2
    · obtain ⟨rfl,rfl⟩ := h
      simp [amend,clear12,trim,edge]
    simp [amend,clear12,h]
  have e := amend_obs n (clear12 (trim A)) (A 1 2)
  rwa [u] at e

theorem mixed12 (b : 21 ≤ n+9) (p : Grade (n+9) (series (n+9) A))
    (h : Residue (series (n+9) A)) :
    6 * diagonal n * (entry (series (n+9) A) 0 1 - entry (series (n+9) A) 1 0) =
      (4*((n+9:ℕ):ℂ)^2 + 7*((n+9:ℕ):ℂ)+24) * factor n * (rhs12 n A - A 1 2) := by
  have q := first_relation p h (by omega)
  rw [constant_read] at q
  have e := origin16 b h
  rw [split12] at e
  have a : rhs12 n A * factor n = -obstruction n (clear12 (trim A)) :=
    div_mul_cancel₀ _ (factor_ne n)
  linear_combination diagonal n * q + (4*((n+9:ℕ):ℂ)^2+7*((n+9:ℕ):ℂ)+24)*(e-a)

theorem iff_mixed12 (b : 21 ≤ n+9) (p : Grade (n+9) (series (n+9) A))
    (h : Residue (series (n+9) A)) :
    entry (series (n+9) A) 0 1 = entry (series (n+9) A) 1 0 ↔ A 1 2 = rhs12 n A := by
  rw [iff16 b p h,split12,rhs12,eq_div_iff (factor_ne n),mul_comm (A 1 2)]
  constructor
  · intro e; linear_combination e
  intro e; linear_combination e

theorem origin_or_more (p : Grade (n+9) (series (n+9) A))
    (h : Residue (series (n+9) A)) (e : entry (series (n+9) A) 0 1 = entry (series (n+9) A) 1 0)
    (v : ∀ i j, i+3*j ≤ n+9 → (Omit i j ∨ Tall (n+9) i j) →
      (i ≠ 1 ∨ j ≠ 2) → A i j = 0) : series (n+9) A = 0 := by
  have u : Small (n+9) (clear12 A) := by
    intro i j w s
    unfold clear12
    split
    · rfl
    exact v _ _ w (.inl s) (by omega)
  have t := recover12 (n:=n) (A:=A) (fun l _ => zero_reading h l)
  have z := (constant_iff p h (by omega)).mpr e
  rw [constant_read] at z
  have r : obstruction n (clear12 A) = 0 := by simp [obstruction,rem_zero u]
  rw [z,mul_zero,r,zero_add,neg_zero,zero_div] at t
  apply detect p h
  constructor
  · intro i j w s
    by_cases c : i=1 ∧ j=2
    · obtain ⟨rfl,rfl⟩ := c
      exact t
    exact v _ _ w (.inl s) (by omega)
  intro i j w
  exact v _ _ w.2.2.1 (.inr w) (by have := w.1; omega)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.split12
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.mixed12
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.iff_mixed12
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.origin_or_more
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
