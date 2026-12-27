import FourJointStep

/-! The admissible region is continuous. The estimate also iterates
along a progression whose first value vanishes on the edge. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

namespace Drift
variable {B H M : ℝ} {k : ℕ}

theorem six (a b c d e l : ℂ) :
    ‖-a-b+c-d-e+l‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖l‖ := by
  linarith only [norm_neg a,norm_sub_le (-a) b,norm_add_le (-a-b) c,
    norm_sub_le (-a-b+c) d,norm_sub_le (-a-b+c-d) e,norm_add_le (-a-b+c-d-e) l]

theorem transport (h : Leader f) (z : BoxBound f H B) {b c d : ℝ}
    (a : 0 ≤ b) (l : b ≤ c) (m : c ≤ d) (s : b+c ≤ H) (u : d ≤ H) :
    ‖(c:ℂ)*f c (c-b) (-(b+d:ℂ)) - (b:ℂ)*f b (c-b) (-(b+d:ℂ))‖ ≤
      (7*b+15*c)*B := by
  have qb : |b| ≤ H := by rw [abs_of_nonneg a]; linarith
  have qc : |c| ≤ H := by rw [abs_of_nonneg (a.trans l)]; linarith
  have qd : |d| ≤ H := by rw [abs_of_nonneg ((a.trans l).trans m)]; exact u
  have i := eight_bound z a (le_refl 0) (by linarith) qc qd
  have j := eight_bound z (a.trans l) (le_refl 0) (by linarith) qb qd
  simp only [Complex.ofReal_zero,add_zero,sub_zero,abs_of_nonneg a,abs_of_nonneg (a.trans l)] at i j
  have v (x : ℝ) (p : 0 ≤ x) (q : |x| ≤ H) :
      ‖2*(x:ℂ)*near f x b c d‖ ≤ 2*x*(3*B) := by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p]
    norm_num
    exact mul_le_mul_of_nonneg_left (near_bound z q a l m s u) (by positivity)
  have y := eight_bound z a (a.trans l) s qb qd
  have w := eight_bound z a (a.trans l) s qc qd
  rw [abs_of_nonpos (sub_nonpos.mpr l)] at y w
  have t := congrArg norm (difference h (b:ℂ) c d)
  rw [norm_mul] at t
  rw [show ‖(2:ℂ)‖ = 2 by norm_num] at t
  have r := t.le.trans (six _ _ _ _ _ _)
  linarith only [i,j,v b a qb,v c (a.trans l) qc,y,w,r]

theorem along (h : Leader f) (z : BoxBound f H B) {b c : ℝ}
    (a : 0 ≤ b) (l : b ≤ c) (s : b+c ≤ H) (small : H ≤ 1) (u : 1-b ≤ H) :
    c * ‖f c (c-b) (-1)‖ ≤ b * ‖f b (c-b) (-1)‖ + (7*b+15*c)*B := by
  have e := transport h z a l (show c ≤ 1-b by linarith) s u
  push_cast at e
  rw [show (b:ℂ) + (1-b) = 1 by ring] at e
  have t := norm_le_norm_sub_add ((c:ℂ)*f c (c-b) (-1)) ((b:ℂ)*f b (c-b) (-1))
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg (a.trans l),abs_of_nonneg a] at t
  linarith only [e,t]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Drift.transport
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Drift.along
end Drift
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
