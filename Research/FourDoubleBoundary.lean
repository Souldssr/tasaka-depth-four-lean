import FourDoubleEdge

/-! # Repeated vertices of the original, unprojected action -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}

theorem repeat_adjacent (h : C₄ n (doubleRow v) = 0) (p x y z : ℂ) :
    whole distance (doubleRow v) p p x y z = 0 := by
  rw [double_whole distance_sym,section_repeat distance_sym]
  change area distance v y z p y p x = 0
  rw [area_rev distance_sym v y z p]
  exact neg_eq_zero.mpr (equal_edge h _ _ _ _ _ _ rfl)

theorem repeat_other (h : C₄ n (doubleRow v) = 0) (p x y z : ℂ) :
    whole distance (doubleRow v) p x p y z = 0 := by
  rw [double_whole distance_sym,loopSum]
  have a : sectionValue distance v p x p y z = 0 := by
    simp only [sectionValue,wedge,triangle_cycle distance_sym _ _ p x p,
      triangle_repeated distance_sym,zero_mul,sub_zero,mul_zero,sum_const_zero]
  have c : sectionValue distance v p y z p x = 0 := by
    have e (i j : ℕ) : triangle distance i j p p x = 0 := by
      rw [← triangle_cycle distance_sym i j x p p,triangle_repeated distance_sym]
    simp only [sectionValue,wedge,e,mul_zero,sub_zero,sum_const_zero]
  have b : sectionValue distance v x p y z p = 0 := by
    change area distance v x p y x z p = 0
    rw [area_swap distance v,area_rev distance_sym v x z p,
      equal_edge h x p z x p y rfl,neg_zero,neg_zero]
  have d : sectionValue distance v y z p x p = 0 := by
    change area distance v y z p y x p = 0
    rw [area_rev distance_sym v y z p,area_swap distance v y p z,
      area_rev distance_sym v y x p,equal_edge h y p x y p z rfl]
    simp
  have e : sectionValue distance v z p x p y = 0 := equal_edge h z p x z p y rfl
  rw [a,b,c,d,e]
  simp

theorem double_boundary (h : C₄ n (doubleRow v) = 0) (x y z : ℂ) :
    original (doubleRow v) 0 x y z = 0 ∧ original (doubleRow v) x 0 y z = 0 ∧
    original (doubleRow v) x y 0 z = 0 ∧ original (doubleRow v) x y z 0 = 0 := by
  have g := whole_cycle distance_sym (double_primitive v)
  simp only [← whole_original]
  exact ⟨repeat_adjacent h _ _ _ _,repeat_other h _ _ _ _,
    (g 0 x y 0 z).trans ((g x y 0 z 0).trans ((g y 0 z 0 x).trans (repeat_other h _ _ _ _))),
    (g 0 0 x y z).symm.trans (repeat_adjacent h _ _ _ _)⟩

#print axioms TasakaFour.EvenRows.Graph.repeat_adjacent
#print axioms TasakaFour.EvenRows.Graph.repeat_other
#print axioms TasakaFour.EvenRows.Graph.double_boundary
end Graph
end
end TasakaFour.EvenRows
