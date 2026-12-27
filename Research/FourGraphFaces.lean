import FourEvenCriterion
import FourLieRelations

/-! # An insertion on symmetric edge labels and its four-vertex Lie value -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}

def Symmetric (K : ℕ → Bi) : Prop := ∀ i x y, K i x y = K i y x

def bi (K : ℕ → Bi) (a b : ℕ) (p x y : ℂ) : ℂ :=
  K a p x * K b p y + K a x y * (K b p x - K b p y)

def tri (K : ℕ → Bi) (a b c : ℕ) (p x y z : ℂ) : ℂ :=
  K a p x * bi K b c p y z + K a x y * (bi K b c p x z - bi K b c p y z) +
  K a y z * (bi K b c p x y - bi K b c p x z)

def quad (K : ℕ → Bi) (a b c d : ℕ) (p x y z w : ℂ) : ℂ :=
  K a p x * tri K b c d p y z w +
  K a x y * (tri K b c d p x z w - tri K b c d p y z w) +
  K a y z * (tri K b c d p x y w - tri K b c d p x z w) +
  K a z w * (tri K b c d p x y z - tri K b c d p x y w)

/-- The three-letter Lie element [c,[a,b]] on four vertices. -/
def face (K : ℕ → Bi) (a b c : ℕ) (p x y z : ℂ) : ℂ :=
  tri K c a b p x y z - tri K c b a p x y z -
  tri K a b c p x y z + tri K b a c p x y z

def triangle (K : ℕ → Bi) (a b : ℕ) (p x y : ℂ) :=
  bi K a b p x y - bi K b a p x y

theorem triangle_rev (sym : Symmetric K) (a b : ℕ) (p x y : ℂ) :
    triangle K a b p x y = -triangle K a b p y x := by
  unfold Symmetric at sym
  simp only [triangle,bi,sym]
  ring

theorem triangle_cycle (sym : Symmetric K) (a b : ℕ) (p x y : ℂ) :
    triangle K a b p x y = triangle K a b x y p := by
  unfold Symmetric at sym
  simp only [triangle,bi,sym]
  ring

theorem face_triangle (sym : Symmetric K) (a b c : ℕ) (p x y z : ℂ) :
    face K a b c p x y z =
    (K c z p - K c p x) * triangle K a b x y z +
    (K c p x - K c x y) * triangle K a b p y z +
    (K c x y - K c y z) * triangle K a b p x z +
    (K c y z - K c z p) * triangle K a b p x y := by
  unfold Symmetric at sym
  simp only [face,tri,triangle,bi,sym]
  ring

theorem face_cycle (sym : Symmetric K) (a b c : ℕ) (p x y z : ℂ) :
    face K a b c p x y z = face K a b c x y z p := by
  rw [face_triangle sym,face_triangle sym,← triangle_cycle sym a b p y z,
    ← triangle_cycle sym a b p x z,← triangle_cycle sym a b p x y]
  ring

theorem face_rev (sym : Symmetric K) (a b c : ℕ) (p x y z : ℂ) :
    face K a b c p x y z = face K a b c p z y x := by
  unfold Symmetric at sym
  simp only [face,tri,bi,sym]
  ring

theorem face_sum (sym : Symmetric K) (a b c : ℕ) (p x y z : ℂ) :
    face K a b c p x y z + face K a b c p y z x + face K a b c p z x y = 0 := by
  unfold Symmetric at sym
  simp only [face,tri,bi,sym]
  ring

#print axioms TasakaFour.EvenRows.Graph.face_triangle
#print axioms TasakaFour.EvenRows.Graph.face_cycle
#print axioms TasakaFour.EvenRows.Graph.face_rev
#print axioms TasakaFour.EvenRows.Graph.face_sum
end Graph
end
end TasakaFour.EvenRows
