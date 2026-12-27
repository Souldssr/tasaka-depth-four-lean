import FourJointSamples

/-! Elimination at common signed evaluations before any use of norms. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

namespace Network
variable {k : ℕ} (p : Grade k g) (h : Residue g)
include p

include h

theorem paired521 : g 5 2 (-1) = g 1 3 (-2) := by
  have a := h.ridge 3 2
  norm_num at a
  exact (equal p (t:=5) (x:=2) (y:=-1) (u:=5) (a:=3) (b:=2)
    (by norm_num) (by norm_num) (by norm_num)).trans a

theorem paired531 : g 5 3 (-1) = g 3 4 (-1) := by
  have a := h.ridge 4 1
  norm_num at a
  exact (equal p (t:=5) (x:=3) (y:=-1) (u:=5) (a:=4) (b:=1)
    (by norm_num) (by norm_num) (by norm_num)).trans a

theorem paired421 : g 4 2 (-1) = g 2 3 (-1) := by
  have a := h.ridge 3 1
  norm_num at a
  exact (equal p (t:=4) (x:=2) (y:=-1) (u:=4) (a:=3) (b:=1)
    (by norm_num) (by norm_num) (by norm_num)).trans a

theorem reverse : 3*g 3 4 (-1) + g 1 3 (-2) = 0 := by
  have e := sample231 p h
  rw [paired521 p h,paired531 p h] at e
  linear_combination (e + 3*h.sample_eq)/32

theorem third : 21*g 4 3 (-2) = 5*g 2 3 (-1) - 24*g 1 3 (-2) := by
  have e := sample132 p h
  rw [paired421 p h] at e
  linear_combination e + 18*reverse p h

theorem fourth : 308*g 2 5 (-1) = 250*g 1 4 (-2) + 20*g 2 3 (-1) -
    64*g 1 3 (-2) - 90*g 3 4 (-2) := by
  linear_combination sample124 p h - 3*h.sample_eq + 12*reverse p h

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Network.reverse
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Network.third
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Network.fourth
end Network
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
