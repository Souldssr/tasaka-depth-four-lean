import FourDoubleRow

/-! # Isolating a single double commutator term by repeating a vertex -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}

theorem section_repeat (sym : Symmetric K) (v : Rows n) (r x y z : ℂ) :
    loopSum (sectionValue K v) r r x y z = sectionValue K v y z r r x := by
  have h (a b : ℕ) : triangle K a b r r x = 0 := by
    rw [← triangle_cycle sym a b x r r,triangle_repeated sym]
  have g (a b : ℕ) : triangle K a b r z r = 0 := by
    rw [triangle_cycle sym,triangle_repeated sym]
  simp only [loopSum,sectionValue,wedge,h,g,triangle_repeated sym,
    zero_mul,mul_zero,sub_zero,sum_const_zero,zero_add,add_zero]

theorem double_repeat (h : C₄ n (doubleRow v) = 0) (p x r y : ℂ)
    (z : p=0 ∨ x=0 ∨ r=0 ∨ y=0) :
    sectionValue evenShift v p x r r y = 0 := by
  rw [← section_repeat even_sym,← double_whole even_sym]
  apply (faces_iff (double_primitive v)).mpr h
  tauto

theorem double_same (h : C₄ n (doubleRow v) = 0) (x y z : ℂ) :
    sectionValue evenShift v 0 x y y z = 0 ∧
    sectionValue evenShift v x 0 y y z = 0 ∧
    sectionValue evenShift v x y 0 0 z = 0 := by
  exact ⟨double_repeat h _ _ _ _ (by simp),double_repeat h _ _ _ _ (by simp),
    double_repeat h _ _ _ _ (by simp)⟩

#print axioms TasakaFour.EvenRows.Graph.section_repeat
#print axioms TasakaFour.EvenRows.Graph.double_repeat
#print axioms TasakaFour.EvenRows.Graph.double_same
end Graph
end
end TasakaFour.EvenRows
