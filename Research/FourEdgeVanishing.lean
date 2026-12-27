import FourEdgeLoop

/-! # The common-edge order is at least the order of a collapsed edge -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}
namespace EdgeOrder
variable {F G : Box} {f g : Tri} {i j k m : ℕ}

theorem cycle_five (h : C₄ n (doubleRow v) = 0) (a x y z : ℂ) :
    parallelArea evenShift v a x y z =
      area evenShift v a y x 0 z a + area evenShift v y x z 0 y a -
      area evenShift v y x z 0 z a - area evenShift v 0 x z 0 y a := by
  have t := (double_iff v).mp h a y x z
  rw [loop_area even_sym] at t
  have e (p r s d : ℂ) := contract evenShift even_sym v p r s d a
  rw [← e 0 x z y,← e y x z y,← e y x z z] at t
  have q (p r s d : ℂ) : area evenShift v p r s 0 a d =
      -area evenShift v p r s 0 d a := by
    rw [area_swap evenShift v p r s,area_rev even_sym,area_swap evenShift v 0 d a]
    ring
  rw [q a y x z,area_rev even_sym v a y x 0 x z] at t
  unfold parallelArea
  linear_combination t

theorem edge_order (h : C₄ n (doubleRow v) = 0) (b : Odd k) (t : Order k (thinArea distance v)) :
    Order k (parallelArea distance v) := by
  apply (order_parallel v b).mp
  intro i hi x y z
  have sum (r l : ℂ → ℂ) : extract i (fun a => r a + l a) =
      extract i r + extract i l := map_add (extract i) r l
  simp only [cycle_five h,extract_sub,sum,shrink_signs t hi var1,
    shrink_signs t hi (cn1 y),shrink_signs t hi (cn1 0),add_zero,sub_zero]

theorem edge_factor (h : C₄ n (doubleRow v) = 0) (b : Odd k)
    (t : ∀ i, i<k → ∀ x y z, extract i (fun a => area distance v 0 a x 0 y z) = 0) :
    ∃ G : Box, Regular G ∧
      ∀ a x y z, area distance v 0 (x-a) (y-a) 0 x z = a^k * G a x y z := by
  obtain ⟨G,p,e⟩ := (edge_order h b t).factor (parallel_laws v).reg
  refine ⟨G,p,fun a x y z => ?_⟩
  rw [← e,parallelArea,area_translate v a,sub_zero,sub_zero]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.edge_order
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.edge_factor
end EdgeOrder
end Graph
end
end TasakaFour.EvenRows
