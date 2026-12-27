import FourJointTransport
import FourJointCube

/-! No nonzero maximum can occur on the indicated two-dimensional
part of a face, uniformly in all sufficiently high degrees. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

namespace Drift
variable {B H M : ℝ} {k : ℕ}

variable {m : ℕ} {b c : ℝ}

theorem face (h : Leader f) (a : Scale m f) (z : Maximum f M)
    (hp : 0 < H) (small : H ≤ 1) (x : 0 ≤ b) (l : b ≤ c)
    (s : b+c ≤ H) (u : 1-b ≤ H) :
    c * ‖f c (c-b) (-1)‖ ≤ (b + (7*b+15*c)*H^m)*M := by
  have i := along h (shrink a z.2.1 hp) x l s small u
  have w := z.2.1 b (c-b) (-1) (abs_le.mpr (by constructor <;> linarith))
    (abs_le.mpr (by constructor <;> linarith)) (by norm_num)
  push_cast at w
  linarith only [i,mul_le_mul_of_nonneg_left w x]

theorem excluded (h : Leader f) (a : Scale m f) (z : Maximum f M)
    (hp : 0 < H) (small : H ≤ 1) (x : 0 ≤ b) (l : b ≤ c)
    (s : b+c ≤ H) (u : 1-b ≤ H) (gap : (7*b+15*c)*H^m < c-b) :
    ‖f c (c-b) (-1)‖ < M := by
  have i := face h a z hp small x l s u
  have v : b + (7*b+15*c)*H^m < c := by linarith
  have y : 0 < c := lt_of_le_of_lt (by have := x.trans l; positivity) v
  exact lt_of_mul_lt_mul_left (i.trans_lt (mul_lt_mul_of_pos_right v z.1)) y.le

theorem sector (h : Leader f) (a : Scale m f) (z : Maximum f M) (d : 47 ≤ m)
    (x : 1/10 ≤ b) (l : 1/10 ≤ c-b) (s : b+c ≤ 9/10) :
    ‖f c (c-b) (-1)‖ < M := by
  apply excluded h a z (H:=9/10) (by norm_num) (by norm_num)
    (by linarith) (by linarith) s (by linarith)
  have i : (9/10:ℝ)^m ≤ 1/140 := by
    apply (pow_le_pow_of_le_one (by norm_num) (by norm_num) d).trans
    norm_num
  have v := mul_le_mul_of_nonneg_left i (by linarith : 0 ≤ 7*b+15*c)
  linarith

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Drift.excluded
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Drift.sector
end Drift
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
