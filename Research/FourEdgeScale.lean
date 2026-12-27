import FourEdgeExtract

/-! # Scaling a coefficient reading and the exceptional exponent two -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}
namespace EdgeOrder
variable {F G : Box} {f g : Tri} {i j k m : ℕ}
open Polynomial

theorem first_eq (p : ℂ[X]) : extract 1 (fun u => p.eval u) = (derivative p).eval 0 := by
  rw [extract_eval,← coeff_zero_eq_eval_zero,coeff_derivative]
  simp

theorem first_scale {h : ℂ → ℂ} (p : Poly1 h) (c : ℂ) :
    extract 1 (fun u => h (c*u)) = c * extract 1 h := by
  obtain ⟨q,hq⟩ := p
  have e : (fun u => h (c*u)) = fun u => (q.comp (C c * Polynomial.X)).eval u := by
    funext t
    rw [hq,eval_comp,eval_mul,eval_C,eval_X]
  rw [e,funext hq,first_eq,first_eq,derivative_comp,eval_mul,eval_comp]
  simp

theorem first_factor (m : ℕ) (c : ℂ) :
    extract 1 (fun u => (1+u)^m * (1-u)^2 * c) = ((m:ℂ)-2) * c := by
  have e : (fun u : ℂ => (1+u)^m * (1-u)^2 * c) = fun u =>
      ((1+Polynomial.X)^m * (1-Polynomial.X)^2 * C c).eval u := by
    funext u
    simp
  rw [e,first_eq]
  simp [derivative_pow]
  left
  ring

theorem first_poly (p : Regular F) (y z : ℂ) (m : ℕ) :
    Poly1 (fun s => extract 1 (fun u => (1+u)^m * (1-u)^2 *
      F (s-s*u) (s+s*u) (y+s*u) (z+s*u))) := by
  have e : Regular (fun u s _ _ => (1+u)^m * (1-u)^2 *
      F (s-s*u) (s+s*u) (y+s*u) (z+s*u)) := by
    have h := (Poly.var 1).mul (Poly.var 0)
    exact (((Poly.cn 1).add (.var 0)).pow m).mul (((Poly.cn 1).sub (.var 0)).pow 2)
      |>.mul (p.subst ((Poly.var 1).sub h) ((Poly.var 1).add h)
        ((Poly.cn y).add h) ((Poly.cn z).add h))
  exact on_line (e.read (extract 1)) var1 (cn1 0) (cn1 0)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.first_factor
end EdgeOrder
end Graph
end
end TasakaFour.EvenRows
