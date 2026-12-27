import FourReflectBinary

/-! A large common x-power forces every possible highest y-slice
to vanish. No choice of a weight or a sample grid is involved. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

theorem transverse_tip (h : Leader f) (l : Even j) (v : Top f (j+1))
    (p : Poly3 g) (s : Scale r g)
    (w : ∀ t x, tip f (j+1) t x = x^q * tip g (j+1) t x) (u : 0 < q) :
    j+1 ≤ r ∧ q ≤ 3*(r-(j+1)+1)+3 := by
  let H := fun t x => tip f (j+1) x t
  let E := fun t x => tip g (j+1) x t
  have e (t x : ℂ) : H t x = t^q * E t x := w x t
  obtain ⟨x,t,z⟩ := v.1
  change H t x ≠ 0 at z
  have t0 : t ≠ 0 := by
    rintro rfl
    exact z (by rw [e,zero_pow u.ne',zero_mul])
  have x0 : x ≠ 0 := by
    rintro rfl
    have a := tip_first h.frame (j+1) 0 t
    rw [neg_zero] at a
    exact z (by dsimp only [H]; linear_combination a/2)
  have nz : E t x ≠ 0 := fun a => z (by rw [e,a,mul_zero])
  have i : j+1 ≤ r := by
    by_contra! a
    exact nz ((line p s (Cap.const 1 x) (Cap.const 1 t) Cap.id).zeroAbove a)
  refine ⟨i,?_⟩
  by_contra! a
  have lines : Lines (r-(j+1)) E := by
    intro b c d k
    simpa only [E,tip,zero_add,one_mul] using slice_cap p s i k d (Cap.const 1 0) 1
  have eq : ∀ b c, equation H b c = 0 := transpose_eq h l v
  have odd : ∀ b c, H b (-c) = -H b c := fun b c => tip_first h.frame (j+1) c b
  have b := binary_gap lines e eq odd a (2/t*x)
  have c : 2/t ≠ 0 := div_ne_zero (by norm_num) t0
  have y := slice_scale p s i 1 (2/t) x t 0
  rw [div_mul_cancel₀ _ t0,mul_zero,slice_axis,slice_axis] at y
  change E 2 (2/t*x) = _ * E t x at y
  rw [edgeValue,e,y] at b
  exact mul_ne_zero (mul_ne_zero c x0) (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (mul_ne_zero (pow_ne_zero _ c) nz)) b

theorem transverse (h : Leader f) (l : Even j) (v : Top f (j+1))
    (p : Poly3 g) (s : Scale r g) (w : ∀ t x y, f t x y = x^q * g t x y) (u : 0 < q) :
    j+1 ≤ r ∧ q ≤ 3*(r-(j+1)+1)+3 := by
  refine transverse_tip h l v p s (q:=q) ?_ u
  intro t x
  rw [tip,tip,funext (w t x),read_mul]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.transverse_tip
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.transverse
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
