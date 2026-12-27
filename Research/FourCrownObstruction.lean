import FourCrownLow
import FourDoubleCriterion

/-! Any counterexample surviving the tail test would give a nonzero
homogeneous invariant of degree at least twelve, with large oscillation.
The converse implication is not needed and is not asserted. -/
namespace TasakaFour.EvenRows.Graph
noncomputable section
open Finset BrownThree Slots
variable {n : ℕ} {v : Rows n}

open EdgeOrder EdgeOrder.Probe

def NoResidue (k : ℕ) : Prop := ∀ f, Grade k f → Residue f → f = 0

theorem noResidue_of_certified {k : ℕ} (c : Certified k) : NoResidue k :=
  fun _ p h => kill_grade c h p

theorem noResidue_small {k : ℕ} (e : k ≤ 5) : NoResidue k :=
  noResidue_of_certified (certified_small k e)

def HighFailure : Prop :=
  ∃ (k : ℕ) (g : Tri), 6 ≤ k ∧ Grade k g ∧ Residue g ∧
    (∀ j ≤ 5, ∀ m (f : Tri), Grade j f → g ≠ timesQ m f) ∧
    ∃ t r s, g t r s ≠ 0 ∧ ∀ a : ℝ, a < 2/9 →
      ∃ x y z u, energy x y z = 46*u^2 ∧ ‖energy x y z‖ ≤ ‖energy t r s‖ ∧
        a * ‖g t r s‖ < ‖g x y z - central g u‖

theorem high_of_directional (e : DirectionalFailure) : HighFailure := by
  obtain ⟨g,h,t,r,s,w,_⟩ := e
  obtain ⟨k,z⟩ := some_part h t r s w
  have p := part_grade h k
  have l := part_residue h (2*k)
  have ne : part (2*k) g ≠ 0 := by intro eq; exact z (by rw [eq]; rfl)
  have b : 6 ≤ k := by
    by_contra! a
    exact ne (parts_zero h (by omega))
  exact ⟨k,part (2*k) g,b,p,l,fun _ a m _ u => no_low_factor l ne a m u,
    t,r,s,z,l.oscillation _ _ _ z⟩

theorem double_of_high (h : ∀ k, 6 ≤ k → NoResidue k) (n : ℕ) : DoubleTest n := by
  intro v c
  by_contra bad
  obtain ⟨k,g,e,p,q,_,t,r,s,z,_⟩ := high_of_directional (double_failure c bad)
  exact z (by rw [h k e g p q]; rfl)

theorem iso_high (h : ¬TasakaSpec.IsomorphismAt (2*n+12)) :
    (∃ v : Rows n, Primitive v ∧ C₄ n v = 0 ∧ ¬Matched v) ∨ HighFailure :=
  (iso_failure h).imp_right high_of_directional

#print axioms TasakaFour.EvenRows.Graph.noResidue_small
#print axioms TasakaFour.EvenRows.Graph.high_of_directional
#print axioms TasakaFour.EvenRows.Graph.double_of_high
#print axioms TasakaFour.EvenRows.Graph.iso_high
end
end TasakaFour.EvenRows.Graph
