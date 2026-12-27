import FourCrownThreshold

/-! Matched directions in three distinct instances of the balance equation.
The signs are kept until the common evaluations have been eliminated. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

namespace Network
variable {k : ℕ} (p : Grade k g) (h : Residue g)
include p

theorem equal {t x y u a b : ℂ} (T : t^2 = u^2) (U : x^2-x*y+y^2 = a^2-a*b+b^2)
    (V : (x*y*(x-y))^2 = (a*b*(a-b))^2) : g t x y = g u a b := by
  apply p.generated (fun f => f t x y = f u a b)
  · rfl
  · intro f₁ f₂ z w; simp only [z,w]
  intro r _ c
  simp only [wave,pow_zero,T,U,V]

include h

set_option maxHeartbeats 1800000 in
theorem sample231 :
    -15*g 2 3 (-1) - 81*g 2 4 (-1) + 216*g 3 4 (-1) + 80*g 5 2 (-1) -
    120*g 5 3 (-1) = 0 := by
  have a := h.sum 2 3 1
  norm_num [balance,lead,around,dress,shell,disc,fence] at a
  have e0 : g 2 1 (-3) = g 2 3 (-1) := by
    apply equal p <;> norm_num
  have e1 : g 2 5 1 = g 2 4 (-1) := by
    apply equal p <;> norm_num
  have e2 : g 3 5 1 = g 3 4 (-1) := by
    apply equal p <;> norm_num
  have e3 : g 5 3 1 = g 5 2 (-1) := by
    apply equal p <;> norm_num
  simp only [e0,e1,e2,e3] at a
  linear_combination a/30240

set_option maxHeartbeats 1800000 in
theorem sample132 :
    6*g 1 3 (-2) - 54*g 3 4 (-1) - 5*g 4 2 (-1) + 21*g 4 3 (-2) = 0 := by
  have a := h.sum 1 3 2
  norm_num [balance,lead,around,dress,shell,disc,fence] at a
  have e0 : g 1 2 (-3) = g 1 3 (-2) := by
    apply equal p <;> norm_num
  have e1 : g 4 1 (-2) = g 4 2 (-1) := by
    apply equal p <;> norm_num
  have e2 : g 4 3 2 = g 4 2 (-1) := by
    apply equal p <;> norm_num
  simp only [e0,e1,e2] at a
  linear_combination a/120960

set_option maxHeartbeats 1800000 in
theorem sample124 :
    -250*g 1 4 (-2) - 5*g 2 3 (-1) + 81*g 2 4 (-1) + 4*g 1 3 (-2) +
    308*g 2 5 (-1) - 36*g 3 4 (-1) + 90*g 3 4 (-2) = 0 := by
  have a := h.sum 1 2 4
  norm_num [balance,lead,around,dress,shell,disc,fence] at a
  have e0 : g 1 2 (-4) = g 1 4 (-2) := by
    apply equal p <;> norm_num
  have e1 : g 2 1 4 = g 2 3 (-1) := by
    apply equal p <;> norm_num
  have e2 : g 2 1 (-4) = g 2 4 (-1) := by
    apply equal p <;> norm_num
  have e3 : g 1 3 5 = g 1 3 (-2) := by
    apply equal p <;> norm_num
  have e4 : g 2 1 (-5) = g 2 5 (-1) := by
    apply equal p <;> norm_num
  have e5 : g 3 1 (-4) = g 3 4 (-1) := by
    apply equal p <;> norm_num
  have e6 : g (-1) 2 (-4) = g 1 4 (-2) := by
    apply equal p <;> norm_num
  have e7 : g 3 2 (-4) = g 3 4 (-2) := by
    apply equal p <;> norm_num
  simp only [e0,e1,e2,e3,e4,e5,e6,e7] at a
  linear_combination a/60480

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Network.sample231
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Network.sample132
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Network.sample124
end Network
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
