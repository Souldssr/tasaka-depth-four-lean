import FourDoubleJoint

/-! Transferring the polynomial obstruction to rows outside the relation space. -/
namespace TasakaFour.EvenRows.Graph
noncomputable section
open Finset BrownThree Slots
variable {n : ℕ} {v : Rows n}

theorem joint_first (e : Joint (form v)) :
    firstOp n ((X n).vecMulLinear v) = 0 := by
  apply first_zero_iff.mpr
  intro x y z w
  have s (t : ℂ) : form ((X n).vecMulLinear v) (y-x) t z w =
      form ((X n).vecMulLinear v) (x-y) t z w := by
    simp only [form,powE_swap _ x y]
  rw [s,s]
  have m : pos2 (R (defect (form v) x y)) z w = 0 := by
    have k : ∀ r s, R (defect (form v) x y) r s = 0 := e x y
    simp [pos2,k]
  simp only [pos2,R,defect] at m
  simp only [project_X,pos2,R]
  linear_combination m

theorem double_joint_iff (v : Rows n) :
    firstOp n ((X n).vecMulLinear (doubleRow v)) = 0 ↔
      ∀ a b x y, area distance v 0 a b 0 x y = 0 := by
  constructor
  · intro e a b x y
    rw [← both_double]
    exact joint_of_front_X (first_zero_iff.mp e) a b x y
  intro z
  apply joint_first
  intro a b x y
  exact (both_double v a b x y).trans (z a b x y)

theorem double_mem (z : ∀ a b x y, area distance v 0 a b 0 x y = 0) :
    doubleRow v ∈ relations n := outer_mem ((double_joint_iff v).mpr z)

theorem double_excess (h : C₄ n (doubleRow v) = 0) (bad : doubleRow v ∉ relations n) :
    ∃ a b x y, area distance v 0 a b 0 x y ≠ 0 ∧
      loopSum (sectionValue evenShift v) 0 a b x y = 0 := by
  have e : ¬∀ a b x y, area distance v 0 a b 0 x y = 0 := fun r => bad (double_mem r)
  push Not at e
  obtain ⟨a,b,x,y,z⟩ := e
  exact ⟨a,b,x,y,z,(double_iff v).mp h a b x y⟩

open EdgeOrder

def DirectionalFailure : Prop :=
  ∃ g : Tri, Residue g ∧ ∃ t r s, g t r s ≠ 0 ∧
    ∀ k : ℝ, k < 2/9 → ∃ i j l w, energy i j l = 46*w^2 ∧
      ‖energy i j l‖ ≤ ‖energy t r s‖ ∧ k * ‖g t r s‖ < ‖g i j l - central g w‖

theorem double_failure (h : C₄ n (doubleRow v) = 0) (bad : doubleRow v ∉ relations n) :
    DirectionalFailure := by
  obtain ⟨a,b,x,y,z,_⟩ := double_excess h bad
  exact double_oscillation h _ _ _ _ z

#print axioms TasakaFour.EvenRows.Graph.double_joint_iff
#print axioms TasakaFour.EvenRows.Graph.double_mem
#print axioms TasakaFour.EvenRows.Graph.double_failure
end
end TasakaFour.EvenRows.Graph
