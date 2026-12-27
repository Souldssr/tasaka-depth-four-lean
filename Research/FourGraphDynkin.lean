import FourGraphPerimeter

/-! # Evaluating the Dynkin projection by the perimeter identity -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}
open Slots

def whole (K : ℕ → Bi) (v : Rows n) (p x y z w : ℂ) :=
  ∑ u, (v u : ℂ) * quad K u.a u.b u.c u.d p x y z w

private theorem reorder (v : Rows n) (q : Quad n → ℂ) (e : Quad n ≃ Quad n) :
    (∑ u, (v (e u) : ℂ) * q u) = ∑ u, (v u : ℂ) * q (e.symm u) := by
  simpa only [Equiv.symm_apply_apply] using e.sum_comp (fun u => (v u : ℂ) * q (e.symm u))

theorem nest_eval (v : Rows n) (q : Quad n → ℂ) :
    (∑ u, (nest n v u : ℂ) * q u) =
    ∑ u : Quad n, (v u : ℂ) * (q u - q ((push3 n).symm u) - q ((push4 n).symm u) +
      q ((flip n).symm ((half n).symm u))) := by
  have e (u : Quad n) :
      nest n v u = v u - v (push3 n u) - v (push4 n u) + v (((flip n).trans (half n)) u) := rfl
  simp only [e,Rat.cast_sub,Rat.cast_add,add_mul,sub_mul,sum_sub_distrib,sum_add_distrib,
    mul_add,mul_sub]
  rw [reorder v q (push3 n),reorder v q (push4 n),reorder v q ((flip n).trans (half n))]
  rfl

theorem dynkin_eval (K : ℕ → Bi) (v : Rows n) (p x y z w : ℂ) :
    whole K (dynkin v) p x y z w =
    ∑ u, (v u : ℂ) * nested K u.a u.b u.c u.d p x y z w := by
  let q : Quad n → ℂ := fun u => quad K u.a u.b u.c u.d p x y z w
  let g := fun u => q u - q ((push3 n).symm u) - q ((push4 n).symm u) +
    q ((flip n).symm ((half n).symm u))
  have e : whole K (dynkin v) p x y z w = ∑ u, ((v - A n v) u : ℂ) * g u := by
    rw [dynkin_eq]
    exact nest_eval _ q
  rw [e]
  simp only [Pi.sub_apply,A_apply,Rat.cast_sub,sub_mul,sum_sub_distrib]
  rw [reorder v g (flip n),← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  simp only [g,q,nested]
  ring!

theorem fourfold (K : ℕ → Bi) (h : Primitive v) (p x y z w : ℂ) :
    4 * whole K v p x y z w =
    ∑ u, (v u : ℂ) * nested K u.a u.b u.c u.d p x y z w := by
  have d : dynkin v = (4:ℚ) • v := by rw [dynkin,h.1,h.2,map_zero,map_zero]; simp
  rw [← dynkin_eval,d,whole,whole,mul_sum]
  apply sum_congr rfl
  intro u _
  simp [mul_assoc]

theorem whole_cycle (sym : Symmetric K) (h : Primitive v) (p x y z w : ℂ) :
    whole K v p x y z w = whole K v x y z w p := by
  apply mul_left_cancel₀ (show (4:ℂ) ≠ 0 by norm_num)
  rw [fourfold K h,fourfold K h]
  apply sum_congr rfl
  intro u _
  rw [cycle sym _ _ _ _ p x y z w]

#print axioms TasakaFour.EvenRows.Graph.dynkin_eval
#print axioms TasakaFour.EvenRows.Graph.whole_cycle
end Graph
end
end TasakaFour.EvenRows
