import FourGraphFaces

/-! # The five cyclic terms of the nested Lie value -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}

set_option maxHeartbeats 3000000 in
theorem right_insert (K : ℕ → Bi) (a b c d : ℕ) (p x y z w : ℂ) :
    quad K c a b d p x y z w - quad K c b a d p x y z w -
    quad K a b c d p x y z w + quad K b a c d p x y z w =
    K d p w * face K a b c p x y z +
    (K d p x - K d p w) * face K a b c x y z w := by
  simp only [quad,face,tri,bi]
  ring

/-- The row indexed by [[[a,b],c],d]. -/
def nested (K : ℕ → Bi) (a b c d : ℕ) (p x y z w : ℂ) : ℂ :=
  (quad K d c a b p x y z w - quad K d c b a p x y z w -
    quad K d a b c p x y z w + quad K d b a c p x y z w) -
  (quad K c a b d p x y z w - quad K c b a d p x y z w -
    quad K a b c d p x y z w + quad K b a c d p x y z w)

theorem perimeter (sym : Symmetric K) (a b c d : ℕ) (p x y z w : ℂ) :
    nested K a b c d p x y z w =
    (K d w p - K d p x) * face K a b c x y z w +
    (K d p x - K d x y) * face K a b c p y z w +
    (K d x y - K d y z) * face K a b c p x z w +
    (K d y z - K d z w) * face K a b c p x y w +
    (K d z w - K d w p) * face K a b c p x y z := by
  rw [nested,right_insert K,sym d w p]
  unfold quad face
  ring

theorem cycle (sym : Symmetric K) (a b c d : ℕ) (p x y z w : ℂ) :
    nested K a b c d p x y z w = nested K a b c d x y z w p := by
  rw [perimeter sym,perimeter sym,← face_cycle sym a b c p y z w,
    ← face_cycle sym a b c p x z w,← face_cycle sym a b c p x y w,
    ← face_cycle sym a b c p x y z]
  ring

#print axioms TasakaFour.EvenRows.Graph.right_insert
#print axioms TasakaFour.EvenRows.Graph.perimeter
#print axioms TasakaFour.EvenRows.Graph.cycle
end Graph
end
end TasakaFour.EvenRows
