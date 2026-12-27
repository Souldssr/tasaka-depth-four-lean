import FourJetPivotA
import FourJetPivotB
import FourJetPivotC
import FourJetPivotD

/-! Combine the triangular certificates and retain the first row as a
separate linear functional on arbitrary mixed remainders. -/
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

theorem ready (i : ℕ) (l : i < 16) : ∃ B, check matrix B i = true := by
  interval_cases i
  · exact ⟨_,pivot0⟩
  · exact ⟨_,pivot1⟩
  · exact ⟨_,pivot2⟩
  · exact ⟨_,pivot3⟩
  · exact ⟨_,pivot4⟩
  · exact ⟨_,pivot5⟩
  · exact ⟨_,pivot6⟩
  · exact ⟨_,pivot7⟩
  · exact ⟨_,pivot8⟩
  · exact ⟨_,pivot9⟩
  · exact ⟨_,pivot10⟩
  · exact ⟨_,pivot11⟩
  · exact ⟨_,pivot12⟩
  · exact ⟨_,pivot13⟩
  · exact ⟨_,pivot14⟩
  · exact ⟨_,pivot15⟩

theorem eliminate {x : ℕ → ℂ} (v : Solves matrix n x) :
    ∀ i < 16, x i = 0 := injective ready v

def diagonal (n : ℕ) : ℂ := horner (dot comb0 (fun l => matrix l 0) 16) (n:ℂ)

theorem first (n : ℕ) : diagonal n ≠ 0 ∧
    ∀ j < 16, j ≠ 0 → horner (dot comb0 (fun l => matrix l j) 16) (n:ℂ) = 0 := by
  have h := pivot0
  unfold check at h
  constructor
  · have a := get_every h (by decide : 0 < 16)
    rw [ite_eq_left rfl] at a
    exact positive a n
  intro j l ne
  have a := get_every h l
  rw [ite_eq_right ne,ite_eq_right (show ¬ weight j < weight 0 by
    rw [show weight 0=0 by rfl]; omega)] at a
  exact vanishes _ a

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.ready
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.eliminate
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.first
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
