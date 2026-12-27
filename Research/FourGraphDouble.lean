import FourGraphSymmetry

/-! # The commutator of two brackets on symmetric edge labels -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}

def wedge (K : ℕ → Bi) (a b c d : ℕ) (p x y z w : ℂ) : ℂ :=
  triangle K a b p x y * triangle K c d p z w -
  triangle K c d p x y * triangle K a b p z w

set_option maxHeartbeats 6000000 in
theorem double_perimeter (sym : Symmetric K) (a b c d : ℕ) (p x y z w : ℂ) :
    nested K a b c d p x y z w - nested K a b d c p x y z w =
    wedge K a b c d p x y z w + wedge K a b c d x y z w p +
    wedge K a b c d y z w p x + wedge K a b c d z w p x y +
    wedge K a b c d w p x y z := by
  rw [perimeter sym,perimeter sym]
  simp only [face_triangle sym,wedge,triangle,bi]
  unfold Symmetric at sym
  simp only [sym]
  ring

theorem triangle_repeated (sym : Symmetric K) (a b : ℕ) (p x : ℂ) :
    triangle K a b p x x = 0 := by
  have e := triangle_rev sym a b p x x
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  linear_combination e

#print axioms TasakaFour.EvenRows.Graph.double_perimeter
#print axioms TasakaFour.EvenRows.Graph.triangle_repeated
end Graph
end
end TasakaFour.EvenRows
