import FourWallCross

/-! Quantitative double reflection at the diagonal b=c=d=1.
The skew relation puts the smaller parameter in front of the bound. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

namespace Wall
open Drift
variable {B H M : ℝ} {m : ℕ}
variable {b c r L : ℝ}

theorem diagonal_bound (z : Envelope f 32 B) {u d : ℝ} (a : 0 ≤ u)
    (b : u ≤ 1/16) (c : 0 ≤ d) (v : d ≤ 17/16) : ‖response f d u‖ ≤ 48*B := by
  apply response_from_lower _ a b c
  intro t x y i j k
  apply z
  have l := abs_nonneg x
  have w := abs_nonneg y
  rw [fits]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem triangle_bound (h : Leader f) (p : Scale m f) (z : Peak f M)
    {u v : ℝ} (a : 0 < u) (b : u < v) (c : v ≤ 1/16) :
    ‖cross f u v‖ ≤ 96*u*(32^m*M) := by
  have y := dilate p z.bound (by norm_num : (0:ℝ) < 32)
  have i := diagonal_bound y (a.trans b).le c (by linarith : 0 ≤ 1+u) (by linarith)
  have j := diagonal_bound y (a.trans b).le c (by linarith : 0 ≤ 1-u) (by linarith)
  push_cast at i j
  rw [cross_skew h,norm_neg,cross,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos a]
  have r := (norm_sub_le _ _).trans (add_le_add i j)
  linarith only [mul_le_mul_of_nonneg_left r a.le]

theorem triangle_signal (h : Leader f) (p : Scale m f) (z : Peak f M)
    (ne : f ≠ 0) (w : 63 ≤ m) {ε : ℝ} (a : 0 < ε) (l : ε ≤ 1/16) :
    ∃ u v : ℝ, 0 < u ∧ u < v ∧ v < ε ∧ 0 < ‖cross f u v‖ ∧
      ‖cross f u v‖ < 42^m*M/4000000 := by
  have e : ∃ u v : ℝ, 0 < u ∧ u < v ∧ v < ε ∧ cross f u v ≠ 0 := by
    by_contra! y
    exact ne (recover_cross h p a y)
  obtain ⟨u,v,i,j,k,g⟩ := e
  refine ⟨u,v,i,j,k,norm_pos_iff.mpr g,?_⟩
  have t : (32/42:ℝ)^m < 1/24000000 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) w).trans_lt (by norm_num)
  rw [div_pow,div_lt_iff₀ (by positivity)] at t
  have q := z.positive
  have r := mul_le_mul_of_nonneg_right (show 96*u ≤ 6 by linarith)
    (by positivity : (0:ℝ) ≤ 32^m*M)
  exact ((triangle_bound h p z i j (k.le.trans l)).trans r).trans_lt
    (by linarith only [mul_lt_mul_of_pos_right t q])

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.diagonal_bound
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.triangle_bound
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.triangle_signal
end Wall
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
