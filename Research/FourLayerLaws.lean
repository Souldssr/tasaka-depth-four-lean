import FourLayerBand

/-! Every first surviving layer inherits the exact equation and both reflection bounds. -/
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

theorem laws (p : Grade k g) (h : Residue g) (l : m ≤ k) (u : Before k m g) :
    MirrorBound (leadBand m g) (2*m+4) ∧ ∀ t x, equation (leadBand m g) t x = 0 := by
  have v := filtered p u
  have y : Leader (dress g) := (leader_quotient _).mpr ⟨g,h,rfl⟩
  by_cases w : leadBand m g = 0
  · rw [w]
    have z : ∀ b c, equation (0 : Binary) b c = 0 := by simp [equation,mix]
    exact ⟨paired_bound (fun {_ _} _ _ => Poly.cn 0) (by simp) z (by simp) (by simp),z⟩
  have a : Top (dress g) (2*(k-m)+8+1) := by
    constructor
    · by_contra! b
      apply w
      rw [← identify v]
      exact funext fun t => funext fun x => b t x
    intro t x i d
    exact (dressed_head v t x).1.zeroAbove d
  have e : Even (2*(k-m)+8) := ⟨k-m+4,by omega⟩
  have z := mirror_top y (Drift.dressed_scale p) e a
  have b := leading_eq y e a
  rw [show 2*(k-m)+8+1 = 2*(k-m)+9 by omega,identify v] at z b
  rw [show 2*k+13-(2*(k-m)+9) = 2*m+4 by omega] at z
  exact ⟨z,b⟩

def skewBand (g : Tri) (m : ℕ) (t x : ℂ) := band m g t x - band m g x t

theorem pair_formula (m : ℕ) (g : Tri) (t x : ℂ) :
    paired (leadBand m g) t x = rim t x * skewBand g m t x := by
  simp only [paired,leadBand,skewBand,rim]
  ring

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.laws
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.pair_formula
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
