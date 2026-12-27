import FourDoubleLift

/-! # Equal edge lengths force vanishing without the even projection -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}

theorem shared (h : C₄ n (doubleRow v) = 0) (x y z : ℂ) :
    area distance v 0 x y 0 x z = 0 := by
  apply joint_restore (M := distance)
  intro t
  rw [joint_swap]
  apply neg_eq_zero.mpr
  apply joint_restore
  intro w
  change area evenShift v 0 x w 0 x t = 0
  rw [area_rev even_sym]
  exact neg_eq_zero.mpr (double_repeat h 0 w x t (by simp))

theorem tri_translate (i j : ℕ) (p x y : ℂ) :
    triangle distance i j p x y = triangle distance i j 0 (x-p) (y-p) := by
  simp only [triangle,bi,distance]
  rw [show (0:ℂ)-(x-p)=p-x by ring,show (0:ℂ)-(y-p)=p-y by ring,
    show x-p-(y-p)=x-y by ring]

theorem area_translate (v : Rows n) (p x y q z w : ℂ) :
    area distance v p x y q z w =
    area distance v 0 (x-p) (y-p) 0 (z-q) (w-q) := by
  apply sum_congr rfl
  intro u _
  rw [tri_translate u.a u.b p x y,tri_translate u.c u.d p x y,
    tri_translate u.a u.b q z w,tri_translate u.c u.d q z w]

theorem equal_edge (h : C₄ n (doubleRow v) = 0) (p x y q z w : ℂ)
    (e : (x-p)^2 = (z-q)^2) : area distance v p x y q z w = 0 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e|e
  · rw [area_translate,e,shared h]
  have a : x-p=q-z := by linear_combination e
  rw [area_swap distance v,← area_cycle distance_sym v w q z,
    area_rev distance_sym v w q z,area_cycle distance_sym v w z q,
    area_translate,a,shared h]
  simp

#print axioms TasakaFour.EvenRows.Graph.shared
#print axioms TasakaFour.EvenRows.Graph.area_translate
#print axioms TasakaFour.EvenRows.Graph.equal_edge
end Graph
end
end TasakaFour.EvenRows
