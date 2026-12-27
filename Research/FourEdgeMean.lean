import FourEdgeArea

/-! # Averaging the two triangles while keeping one vertex fixed -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}
namespace EdgeOrder
variable {F G : Box} {f g : Tri} {i j k m : ℕ}

theorem tri_signs (i j : ℕ) (a x y : ℂ) :
    4 * triangle evenShift i j a x y =
      triangle distance i j a x y + triangle distance i j a x (-y) +
      triangle distance i j (-a) x y + triangle distance i j (-a) x (-y) := by
  simp only [triangle,bi,distance,evenShift,sub_neg_eq_add,
    show -a-x=-(a+x) by ring,show -a-y=-(a+y) by ring,show -a+y=-(a-y) by ring,powE_neg]
  ring

theorem area_mean (v : Rows n) (a x y w z : ℂ) :
    8 * area evenShift v a x y 0 w z =
    area distance v a x y 0 w z + area distance v a x (-y) 0 w z +
      area distance v a x y 0 w (-z) + area distance v a x (-y) 0 w (-z) +
    (area distance v (-a) x y 0 w z + area distance v (-a) x (-y) 0 w z +
      area distance v (-a) x y 0 w (-z) + area distance v (-a) x (-y) 0 w (-z)) := by
  simp only [area,Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  have l (i j : ℕ) : triangle evenShift i j a x y =
      (triangle distance i j a x y + triangle distance i j a x (-y) +
       triangle distance i j (-a) x y + triangle distance i j (-a) x (-y)) / 4 := by
    linear_combination tri_signs i j a x y / 4
  have r (i j : ℕ) : triangle evenShift i j 0 w z =
      (triangle distance i j 0 w z + triangle distance i j 0 w (-z)) / 2 := by
    linear_combination tri_mean i j w z / 2
  rw [l,l,r,r]
  ring

theorem order_parallel (v : Rows n) (b : Odd k) :
    Order k (parallelArea evenShift v) ↔ Order k (parallelArea distance v) := by
  rw [← (parallel_laws v).odd_order b]
  have e (x y z : ℂ) : (fun a => signed (parallelArea distance v) a x y z) =
      (8:ℂ) • (fun a => parallelArea evenShift v a x y z) := by
    funext a
    exact (area_mean v a x y x z).symm
  simp only [Order,e,map_smul,smul_eq_mul,mul_eq_zero,OfNat.ofNat_ne_zero,false_or]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.order_parallel
end EdgeOrder
end Graph
end
end TasakaFour.EvenRows
