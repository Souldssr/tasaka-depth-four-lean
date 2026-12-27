import FourJointTransport
import FourJointCube

/-! Simultaneous contraction along an entire arithmetic progression.
The error is summed after cancellation of the intermediate terms. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

namespace Drift
variable {B H M : ℝ} {k : ℕ}

theorem ladder (h : Leader f) (z : BoxBound f H B) (small : H ≤ 1)
    {r : ℝ} (pos : 0 < r) (first : 1-r ≤ H) (n : ℕ) (hn : 1 ≤ n)
    (edge : (2*(n:ℝ)-1)*r ≤ H) :
    ((n:ℝ)*r) * ‖f ((n:ℂ)*r) r (-1)‖ ≤
      (11*(n:ℝ)^2 + 4*n - 15) * r * B := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n = 0
    · subst n
      norm_num [h.edge]
    have i : 1 ≤ n := by omega
    have l : 1 ≤ (n:ℝ) := by exact_mod_cast i
    push_cast at edge ⊢
    have a : r ≤ (n:ℝ)*r := le_mul_of_one_le_left pos.le l
    have v := ih i (by linarith only [edge,pos])
    have q := along h z (b:=(n:ℝ)*r) (c:=((n:ℝ)+1)*r)
      (pos.le.trans a) (by linarith) (by linarith only [edge]) small
      (by linarith only [first,a])
    push_cast at q
    rw [show ((n:ℂ)+1)*r - (n:ℂ)*r = (r:ℂ) by ring] at q
    linarith only [v,q]

theorem progress (h : Leader f) {m : ℕ} (a : Scale m f) (u : Maximum f M)
    {r : ℝ} (pos : 0 < r) (first : 1-r ≤ H) (hp : 0 < H) (small : H ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) (edge : (2*(n:ℝ)-1)*r ≤ H) :
    ‖f ((n:ℂ)*r) r (-1)‖ ≤ (11*(n:ℝ)+4) * H^m * M := by
  have mp := u.1
  have i : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have e := ladder h (shrink a u.2.1 hp) small pos first n hn edge
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)*r by positivity)
  linarith only [e,show 0 ≤ r * H^m * M by positivity]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Drift.ladder
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Drift.progress
end Drift
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
