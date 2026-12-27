import FourJointEliminate

/-! A real two-parameter stencil. Taking the difference before norms
leaves two evaluations on the same line. Every other term fits in the
smaller box with side parameter max (b+c) d. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

namespace Drift
variable {B H M : ℝ} {k : ℕ}

def BoxBound (f : Tri) (H B : ℝ) : Prop :=
  ∀ t x y : ℝ, |t| ≤ H → |x| ≤ H → |y| ≤ H → ‖f t x y‖ ≤ B

def near (f : Tri) (t b c d : ℂ) :=
  f t (c-b) (d-b) - f t (c+b) (c-d) + f t (c+b) (-d+b)

theorem separate (h : Frame f) (t b c d : ℂ) :
    four f t b c d = near f t b c d + f t (c-b) (-(b+d)) := by
  have z := h.mirror t (c+b) (d+b)
  rw [show c+b-(d+b) = c-d by ring] at z
  rw [four,near,z,show -d-b = -(b+d) by ring]
  ring

theorem difference (h : Leader f) (b c d : ℂ) :
    2*(c*f c (c-b) (-(b+d)) - b*f b (c-b) (-(b+d))) =
      -(eight f b 0 0 c d) - eight f c 0 0 b d +
        2*b*near f b b c d - 2*c*near f c b c d -
        eight f b c 0 b d + eight f b c 0 c d := by
  have a := test_eq f b c d
  rw [h.sum,mul_zero,test] at a
  have e (t : ℂ) : eight f t 0 b c d =
      2*t*(near f t b c d + f t (c-b) (-(b+d))) := by
    rw [eight,add_zero,sub_zero,separate h.frame]; ring
  rw [e,e] at a
  linear_combination a

theorem near_bound (z : BoxBound f H B) {t b c d : ℝ} (ht : |t| ≤ H)
    (a : 0 ≤ b) (l : b ≤ c) (m : c ≤ d) (s : b+c ≤ H) (u : d ≤ H) :
    ‖near f t b c d‖ ≤ 3*B := by
  unfold near
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
  have q := z t (c-b) (d-b) ht (abs_le.mpr (by constructor <;> linarith))
    (abs_le.mpr (by constructor <;> linarith))
  have r := z t (c+b) (c-d) ht (abs_le.mpr (by constructor <;> linarith))
    (abs_le.mpr (by constructor <;> linarith))
  have w := z t (c+b) (-d+b) ht (abs_le.mpr (by constructor <;> linarith))
    (abs_le.mpr (by constructor <;> linarith))
  push_cast at q r w
  linarith only [q,r,w]

theorem four_bound (z : BoxBound f H B) {t x y : ℝ} (a : |t| ≤ H) (l : |x| ≤ H)
    (m : |y| ≤ H) : ‖four f t 0 x y‖ ≤ 4*B := by
  have q := z t x y a l m
  have r := z t x (-y) a l (by rwa [abs_neg])
  push_cast at r
  simp only [four,sub_zero,add_zero]
  generalize f (t:ℂ) (x:ℂ) (y:ℂ) = v at *
  generalize f (t:ℂ) (x:ℂ) (-(y:ℂ)) = w at *
  linarith only [q,r,norm_add_le v w,norm_add_le (v+w) v,norm_add_le (v+w+v) w]

theorem eight_bound (z : BoxBound f H B) {b c x y : ℝ} (a : 0 ≤ b) (l : 0 ≤ c)
    (s : b+c ≤ H) (u : |x| ≤ H) (v : |y| ≤ H) :
    ‖eight f b c 0 x y‖ ≤ ((b+c)+|b-c|)*(4*B) := by
  have i := four_bound z (t:=b-c) (abs_le.mpr (by constructor <;> linarith)) u v
  have j := four_bound z (t:=b+c) (abs_le.mpr (by constructor <;> linarith)) u v
  push_cast at i j
  rw [eight]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,← Complex.ofReal_add,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg a l),add_mul (b+c) |b-c|]
  push_cast
  exact add_le_add (mul_le_mul_of_nonneg_left i (add_nonneg a l))
    (mul_le_mul_of_nonneg_left j (abs_nonneg _))

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Drift.difference
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Drift.eight_bound
end Drift
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
