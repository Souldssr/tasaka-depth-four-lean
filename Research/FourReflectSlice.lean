import FourReflectDegree

/-! A coefficient of order j in the free variable leaves only
r-j degrees for all affine changes of the other variables. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

def slice (f : Tri) (j : ℕ) (z : ℂ) : Tri := fun t x y =>
  extract j (fun d => f t x (y+z*d))

theorem slice_poly (p : Poly3 f) (j : ℕ) (z : ℂ) : Poly3 (slice f j z) := by
  have w : Regular (fun d t x y => f t x (y+z*d)) :=
    p _ _ _ (.var 1) (.var 2) ((Poly.var 3).add ((Poly.cn z).mul (.var 0)))
  exact w.read (extract j)

theorem read_dilate (j : ℕ) {a : ℂ → ℂ} (p : Poly1 a) (c : ℂ) :
    extract j (fun x => a (c*x)) = c^j * extract j a := by
  obtain ⟨s,e⟩ := p
  have t : (fun x => a (c*x)) = fun x => (s.comp (C c*Polynomial.X)).eval x := by
    funext x
    rw [e,eval_comp,eval_mul,eval_C,eval_X]
  rw [t,funext e,extract_eval,extract_eval,comp_C_mul_X_coeff,mul_comm]

theorem slice_scale (p : Poly3 f) (h : Scale r f) (v : j ≤ r) (z : ℂ) :
    Scale (r-j) (slice f j z) := by
  intro c t x y
  have k : Poly1 (fun a => slice f j z (a*t) (a*x) (a*y)) :=
    affine_ray (slice_poly p _ _) _ _ _
  have s := gap1 k (r-j) (slice f j z t x y)
  apply sub_eq_zero.mp
  apply cancel_off s _ c
  intro a ha
  have u : Poly1 (fun d => f (a*t) (a*x) (a*y+z*d)) :=
    on_line p (cn1 _) (cn1 _) ⟨C (a*y)+C z*Polynomial.X,fun d => by simp⟩
  have e := read_dilate j u a
  have w (d : ℂ) : f (a*t) (a*x) (a*y+z*(a*d)) = a^r*f t x (y+z*d) := by
    rw [show a*y+z*(a*d) = a*(y+z*d) by ring,h]
  simp only [w,read_mul] at e
  apply sub_eq_zero.mpr
  apply mul_left_cancel₀ (pow_ne_zero j ha)
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le v]
  exact e.symm

theorem slice_cap (p : Poly3 f) (h : Scale r f) (v : j ≤ r) {t x y : ℂ → ℂ}
    (a : Cap 1 t) (b : Cap 1 x) (c : Cap 1 y) (z : ℂ) :
    Cap (r-j) (fun u => extract j (fun d => f (t u) (x u) (y u+z*d))) :=
  line (slice_poly p j z) (slice_scale p h v z) a b c

theorem four_cap (p : Poly3 f) (h : Scale r f) (v : j ≤ r) {t l x : ℂ → ℂ}
    (a : Cap 1 t) (b : Cap 1 l) (c : Cap 1 x) :
    Cap (r-j) (fun u => extract j (fun d => four f (t u) (l u) (x u) d)) := by
  have neg : Cap 1 (fun u => -l u) := by simpa using b.times (-1)
  have e := (((slice_cap p h v a (c.sub b) neg 1).add
    (slice_cap p h v a (c.sub b) neg (-1))).add
    (slice_cap p h v a (c.add b) b 1)).add (slice_cap p h v a (c.add b) b (-1))
  simp only [four,read_plus,sub_eq_add_neg]
  simpa only [one_mul,neg_mul,sub_eq_add_neg,add_comm] using e

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.slice_scale
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.four_cap
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
