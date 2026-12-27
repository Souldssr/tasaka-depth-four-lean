import FourReflectBlock

/-! The low block determines the entire solution, even when the
two individual solutions are not known to vanish. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

variable {k : ℕ}

theorem sub_solution (p : Grade k f) (h : Residue f) (s : Grade k g) (l : Residue g) :
    Residue (fun t x y => f t x y - g t x y) := by
  let F : Tri := fun t x y => f t x y - g t x y
  refine ⟨(p.sub s).toInvariant,?_⟩
  have u (b a x y : ℂ) : around (dress F) b a x y =
      around (dress f) b a x y - around (dress g) b a x y := by
    simp only [around,dress,F]
    ring
  have w (b c a x y : ℂ) : lead (dress F) b c a x y =
      lead (dress f) b c a x y - lead (dress g) b c a x y := by
    simp only [lead,u]
    ring
  intro b c d
  change balance (lead (dress F)) b c d = 0
  have e := h.sum b c d
  have r := l.sum b c d
  simp only [balance,w] at e r ⊢
  linear_combination e - r

theorem determined (p : Grade k f) (h : Residue f) (s : Grade k g) (l : Residue g)
    (e : ∀ i, 2*i ≤ k+7 → ∀ j, 10*j ≤ 3*k+7 → i+3*j ≤ k → entry f i j = entry g i j) :
    f = g := by
  have b : LowBlock k (fun t x y => f t x y - g t x y) := by
    intro i a j c d
    have w : row (fun t x y => f t x y - g t x y) i =
        fun y => row f i y - row g i y := funext fun y => read_minus _ _ _
    rw [entry,w,read_minus]
    exact sub_eq_zero.mpr (e i a j c d)
  exact sub_eq_zero.mp (detect (p.sub s) (sub_solution p h s l) b : f - g = 0)

theorem witness (p : Grade k g) (h : Residue g) (ne : g ≠ 0) :
    ∃ i j, 2*i ≤ k+7 ∧ 10*j ≤ 3*k+7 ∧ i+3*j ≤ k ∧ entry g i j ≠ 0 := by
  by_contra! v
  exact ne (detect p h fun i a j c d => v i j a c d)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.determined
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.witness
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
