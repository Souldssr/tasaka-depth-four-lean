import FourJetMode

/-! # The three-term recurrence left by the five differences -/
namespace TasakaFour.Column.Jet
noncomputable section
open Finset Curvature FaceConditions
variable {s n m r : ℕ} {f g : Slice} {a b c d : ℚ}
variable {u : Flow}

theorem Mode.recurrence (h : Mode 1 1 u) (e : screen u = 0) (n i j : ℕ) :
    4 * u n (i+3) (j+7) - 17 * u n (i+5) (j+5) + 4 * u n (i+7) (j+3) = 0 := by
  have a1 (n i j : ℕ) : kill 1 0 u n i j =
      1 * u n (i+0) (j+2) + 2 * u n (i+1) (j+1) := by
    rw [kill,h n]
    simp only [Pi.sub_apply,sq,dir]
    ring
  have a2 (n i j : ℕ) : kill 0 1 (kill 1 0 u) n i j =
      2 * u n (i+1) (j+3) + 5 * u n (i+2) (j+2) + 2 * u n (i+3) (j+1) := by
    rw [kill,(h.after 1 0) n]
    simp only [Pi.sub_apply,sq,dir,a1]
    ring
  have a3 (n i j : ℕ) : kill 1 (-1) (kill 0 1 (kill 1 0 u)) n i j =
      8 * u n (i+2) (j+4) + 20 * u n (i+3) (j+3) + 8 * u n (i+4) (j+2) := by
    rw [kill,((h.after 1 0).after 0 1) n]
    simp only [Pi.sub_apply,sq,dir,a2]
    ring
  have a4 (n i j : ℕ) : kill (-2) 1 (kill 1 (-1) (kill 0 1 (kill 1 0 u))) n i j =
      48 * u n (i+3) (j+5) + 96 * u n (i+4) (j+4) + -12 * u n (i+5) (j+3) + -24 * u n (i+6) (j+2) := by
    rw [kill,(((h.after 1 0).after 0 1).after 1 (-1)) n]
    simp only [Pi.sub_apply,sq,dir,a3]
    ring
  have a5 (n i j : ℕ) : kill 1 (-2) (kill (-2) 1 (kill 1 (-1) (kill 0 1 (kill 1 0 u)))) n i j =
      -144 * u n (i+3) (j+7) + 612 * u n (i+5) (j+5) + -144 * u n (i+7) (j+3) := by
    rw [kill,((((h.after 1 0).after 0 1).after 1 (-1)).after (-2) 1) n]
    simp only [Pi.sub_apply,sq,dir,a4]
    ring
  have z : screen u n i j = 0 := by rw [e]; rfl
  rw [screen,a5] at z
  linear_combination -z/36

#print axioms TasakaFour.Column.Jet.Mode.recurrence
end
end TasakaFour.Column.Jet
