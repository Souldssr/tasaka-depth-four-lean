import FourTriplePoint

/-! # Specializations of a primitive kernel element on a three-vertex set -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}

theorem triple_skew (h : Primitive v) (x y : ℂ) :
    original v 0 0 x y = -original v 0 0 y x := by
  apply mul_left_cancel₀ (show (4:ℂ) ≠ 0 by norm_num)
  rw [← whole_original,← whole_original,mul_neg,
    whole_thrice distance_sym h,whole_thrice distance_sym h,← sum_neg_distrib]
  apply sum_congr rfl
  intro u _
  rw [triangle_rev distance_sym _ _ 0 x y]
  ring

theorem triple_progression (h : Primitive v) (x : ℂ) : original v 0 0 x (2*x) = 0 := by
  have z (i j : ℕ) : triangle distance i j 0 x (2*x) = 0 := by
    have f := tri_reflect i j (2*x) x
    rw [show 2*x-x=x by ring] at f
    rw [triangle_rev distance_sym]
    linear_combination (-1/2:ℂ) * f
  apply mul_left_cancel₀ (show (4:ℂ) ≠ 0 by norm_num)
  rw [← whole_original,whole_thrice distance_sym h]
  simp only [z,mul_zero,sum_const_zero]

theorem triple_special (h : Primitive v) (e : C₄ n v = 0) (x y : ℂ)
    (a : y=0 ∨ y=x ∨ y= -x ∨ y=2*x ∨ y= -(2*x) ∨ x=2*y ∨ x= -(2*y)) :
    original v 0 0 x y = 0 := by
  have d (t : ℂ) : original v 0 0 t t = 0 := by
    apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
    linear_combination triple_skew h t t
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have f := triple_odd h e x 0
    rw [neg_zero] at f
    apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
    linear_combination f
  · exact d _
  · rw [triple_odd h e,neg_neg,d,neg_zero]
  · exact triple_progression h _
  · rw [triple_odd h e,neg_neg,triple_progression h,neg_zero]
  · rw [triple_skew h,triple_progression h,neg_zero]
  · rw [triple_skew h,triple_odd h e,neg_neg,neg_neg,triple_progression h]

#print axioms TasakaFour.EvenRows.Graph.triple_skew
#print axioms TasakaFour.EvenRows.Graph.triple_progression
#print axioms TasakaFour.EvenRows.Graph.triple_special
end Graph
end
end TasakaFour.EvenRows
