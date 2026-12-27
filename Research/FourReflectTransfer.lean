import FourReflectWidth

/-! The same support bound holds after division by the full common
power of t. It reaches the plane t=0 by polynomial continuation. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

theorem slice_axis (g : Tri) (j : ℕ) (t x : ℂ) :
    slice g j 1 t x 0 = extract j (g t x) := by
  simp only [slice,one_mul,zero_add]

theorem width_all (h : Leader f) (p : Poly3 g) (s : Scale r g)
    (e : ∀ t x y, f t x y = t^q*g t x y) {t x : ℂ}
    (w : extract j (g t x) ≠ 0) : q+3*j ≤ 3*r+6 := by
  have v : j ≤ r := by
    by_contra! l
    exact w ((line p s (Cap.const 1 t) (Cap.const 1 x) Cap.id).zeroAbove l)
  by_contra! z
  apply w
  rw [← slice_axis]
  have k (y : ℂ) : slice g j 1 2 y 0 = 0 := by
    rw [slice_axis]
    apply (mul_eq_zero.mp (show (2:ℂ)^q*extract j (g 2 y) = 0 from ?_)).resolve_left
      (pow_ne_zero _ (by norm_num))
    rw [← read_mul,← funext (e 2 y)]
    exact not_ne_iff.mp fun a => (not_le.mpr z) (width h p s e a)
  apply cancel_off (on_line (slice_poly p j 1) var1 (cn1 x) (cn1 0)) _ t
  intro u a
  have y := slice_scale p s v 1 (2/u) u x 0
  rw [div_mul_cancel₀ _ a,mul_zero,k] at y
  exact (mul_eq_zero.mp y.symm).resolve_left (pow_ne_zero _ (div_ne_zero (by norm_num) a))

theorem polynomial_width (h : Leader f) (p : Poly3 g) (s : Scale r g)
    (e : ∀ t x y, f t x y = t^q*g t x y) {t x : ℂ} {P : ℂ[X]}
    (a : ∀ y, g t x y = P.eval y) (nz : P ≠ 0) :
    q+3*P.natDegree ≤ 3*r+6 ∧ P.natDegree ≤ r := by
  have v : extract P.natDegree (g t x) ≠ 0 := by
    rw [funext a,extract_eval]
    exact leadingCoeff_ne_zero.mpr nz
  refine ⟨width_all h p s e v,?_⟩
  by_contra! l
  exact v ((line p s (Cap.const 1 t) (Cap.const 1 x) Cap.id).zeroAbove l)

theorem quotient_anti (h : Frame f) (p : Poly3 g)
    (e : ∀ t x y, f t x y = t^q*g t x y) (t x y : ℂ) : g t x y = -g t y x := by
  apply sub_eq_zero.mp
  apply cancel_off (h:=fun u => g u x y - -g u y x)
    (on_line (f:=fun a b c => g a b c - -g a c b)
      (fun _ _ _ i j k => (p _ _ _ i j k).sub (p _ _ _ i k j).neg)
      var1 (cn1 x) (cn1 y)) _ t
  intro u a
  have b := h.anti u y x
  rw [e,e,← mul_neg] at b
  exact sub_eq_zero.mpr (mul_left_cancel₀ (pow_ne_zero q a) b)

theorem quotient_mirror (h : Frame f) (p : Poly3 g)
    (e : ∀ t x y, f t x y = t^q*g t x y) (t x y : ℂ) : g t x (x-y) = -g t x y := by
  apply sub_eq_zero.mp
  apply cancel_off (h:=fun u => g u x (x-y) - -g u x y)
    (on_line (f:=fun a b c => g a b (b-c) - -g a b c)
      (fun _ _ _ i j k => (p _ _ _ i j (j.sub k)).sub (p _ _ _ i j k).neg)
      var1 (cn1 x) (cn1 y)) _ t
  intro u a
  have b := h.mirror u x y
  rw [e,e,← mul_neg] at b
  exact sub_eq_zero.mpr (mul_left_cancel₀ (pow_ne_zero q a) b)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.width_all
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.polynomial_width
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
