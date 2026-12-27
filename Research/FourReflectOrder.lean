import FourReflectAxes

/-! The width estimate meets the three-axis estimate. A nonzero
first slice after removing t^q forces q ≤ r+3. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

theorem low_slice (h : Leader f) (p : Poly3 g) (s : Scale r g)
    (e : ∀ t x y, f t x y = t^q*g t x y) (even : Even r)
    {P : ℂ[X]} (a : ∀ y, g 0 1 y = P.eval y) (nz : P ≠ 0) :
    q+3*P.natDegree ≤ 3*r+6 ∧ 2*r+3 ≤ 3*P.natDegree := by
  obtain ⟨i,l⟩ := polynomial_width h p s e a nz
  have b (x : ℂ) (hx : x ≠ 0) : x^r*P.eval x⁻¹ = -P.eval x := by
    have w := s x 0 1 x⁻¹
    rw [mul_zero,mul_one,mul_inv_cancel₀ hx,quotient_anti h.frame p e 0 x 1,a,a] at w
    exact w.symm
  have u (x : ℂ) : P.eval (1-x) = -P.eval x := by
    rw [← a,← a,quotient_mirror h.frame p e]
  have v := b (-1) (by norm_num)
  rw [even.neg_one_pow,one_mul,inv_neg,inv_one] at v
  have x : P.eval (-1) = 0 := by linear_combination v / 2
  have y : P.eval 2 = 0 := by
    have t := u (-1)
    rw [x,neg_zero] at t
    norm_num at t
    exact t
  have z : P.eval (1/2) = 0 := by
    have t := u (1/2)
    rw [show (1:ℂ)-1/2 = 1/2 by norm_num] at t
    linear_combination t / 2
  have c := three_roots nz _ (paired_axes l b u) x y z
  exact ⟨i,by omega⟩

theorem plane_zero (h : Leader f) (p : Poly3 g) (s : Scale r g)
    (e : ∀ t x y, f t x y = t^q*g t x y) (even : Even r)
    (v : r+3 < q) (x y : ℂ) : g 0 x y = 0 := by
  obtain ⟨P,a⟩ := on_line p (cn1 0) (cn1 1) var1
  have z : P = 0 := by
    by_contra ne
    have t := low_slice h p s e even a ne
    omega
  have w (b : ℂ) : g 0 1 b = 0 := (a b).trans (by rw [z,eval_zero])
  apply cancel_off (on_line p (cn1 0) var1 (cn1 y)) _ x
  intro t ht
  have u := s t 0 1 (y/t)
  rw [mul_zero,mul_one,mul_div_cancel₀ _ ht,w,mul_zero] at u
  exact u

theorem order_bound (h : Leader f) (p : Poly3 g) (s : Scale r g)
    (e : ∀ t x y, f t x y = t^q*g t x y) (even : Even r)
    {x y : ℂ} (ne : g 0 x y ≠ 0) : q ≤ r+3 := by
  by_contra! a
  exact ne (plane_zero h p s e even a x y)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.low_slice
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.plane_zero
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.order_bound
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
