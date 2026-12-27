import FourCrownScale

/-! A strict estimate after extracting the common divisor. All scales
are allowed, including zero by polynomial continuation. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

theorem affine_ray (p : Poly3 g) (a b c : ℂ) :
    Poly1 (fun u => g (u*a) (u*b) (u*c)) := by
  simpa only [mul_comm a,mul_comm b,mul_comm c] using
    on_line p (times1 a) (times1 b) (times1 c)

theorem Residue.ray (h : Residue g) (u : ℂ) :
    27*g (2*u) (4*u) (-u) + 5*g (2*u) (3*u) (-u) = 16*g u (3*u) (-2*u) := by
  let r : Tri := fun v _ _ =>
    27*g (2*v) (4*v) (-v) + 5*g (2*v) (3*v) (-v) - 16*g v (3*v) (-2*v)
  have p : Poly3 r := by
    intro _ _ _ a _ _
    have w := (Poly.cn 2).mul a
    have k := (Poly.cn 3).mul a
    exact (((Poly.cn 27).mul (h.poly _ _ _ w ((Poly.cn 4).mul a) a.neg)).add
      ((Poly.cn 5).mul (h.poly _ _ _ w k a.neg))).sub
      ((Poly.cn 16).mul (h.poly _ _ _ a k ((Poly.cn (-2)).mul a)))
  apply sub_eq_zero.mp
  apply cancel_off (on_line p var1 (cn1 0) (cn1 0)) _ u
  intro v hv
  have e := (h.zoomed v hv).sample_eq
  simpa only [r,zoom,mul_comm v,mul_one,one_mul,neg_one_mul,sub_eq_zero] using e

theorem Residue.origin (h : Residue g) : g 0 0 0 = 0 := by
  have z := h.ray 0
  simp only [mul_zero,neg_zero] at z
  linear_combination z/16

theorem Residue.contract (h : Residue g) (u : ℂ) :
    ‖g (2*u) (4*u) (-u)‖ ≤ (7/9:ℝ) *
      max ‖g u (3*u) (-2*u)‖ ‖g (2*u) (3*u) (-u)‖ := by
  have e := eq_sub_of_add_eq (h.ray u)
  have z := (congrArg norm e).le.trans (norm_sub_le _ _)
  rw [norm_mul,norm_mul,norm_mul] at z
  norm_num at z
  rw [← neg_mul] at z
  have a := le_max_left ‖g u (3*u) (-2*u)‖ ‖g (2*u) (3*u) (-u)‖
  have b := le_max_right ‖g u (3*u) (-2*u)‖ ‖g (2*u) (3*u) (-u)‖
  linarith only [z,a,b]

/-- The argument corresponding to the triple (2,4,-1) can never
carry a nonzero maximum over this three-point set. -/
theorem Residue.no_peak (h : Residue g) (u : ℂ)
    (a : ‖g u (3*u) (-2*u)‖ ≤ ‖g (2*u) (4*u) (-u)‖)
    (b : ‖g (2*u) (3*u) (-u)‖ ≤ ‖g (2*u) (4*u) (-u)‖) :
    g (2*u) (4*u) (-u) = 0 := by
  apply norm_le_zero_iff.mp
  linarith only [h.contract u,max_le a b]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Residue.origin
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Residue.contract
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Residue.no_peak

end
end TasakaFour.EvenRows.Graph.EdgeOrder
