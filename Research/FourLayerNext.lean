import FourLayerShell
import FourLayerBase

/-! Identify the second nontrivial centered coefficient, with the
contribution of the constant term still present. -/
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

def top0 (g : Tri) (t x : ℂ) := rim t x * entry g 0 0

def top1 (k : ℕ) (g : Tri) (t x : ℂ) :=
  rim t x * (x^2 * (entry g 0 1 - (k:ℂ)*(k+1)/2*entry g 0 0) + t^2 * entry g 1 0) +
    correction k t x * entry g 0 0

theorem next_head (p : Grade k g) (h : 1 ≤ k) (t x : ℂ) :
    Head (2*k+7) (fun y => dress g t x y - top0 g t x * (y-x/2)^(2*k+9)) (top1 k g t x) := by
  let c := entry g 0 0
  have i : Grade k (rest0 k g) := p.sub (gradeBasic k c)
  have a := dressed_head (filtered i (origin p)) t x
  rw [leadBand,next_band p,show 2*(k-1)+9=2*k+7 by omega] at a
  have b := (rem_head k t x).mul (Head.const c)
  rw [Nat.add_zero] at b
  have e : (fun y => dress g t x y - top0 g t x * (y-x/2)^(2*k+9)) =
      fun y => dress (rest0 k g) t x y + rem k t x y * c := by
    funext y
    simp only [dress,rest0,basic,top0,rem,c]
    ring
  rw [e]
  exact a.add b

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.next_head
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
