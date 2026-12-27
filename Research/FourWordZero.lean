import FourWordSystem

/-! # Permuting the zero letter and recovering the initial moments -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {A B C D m d r k : ℕ}

theorem actZero (g : Slice) (a : ℕ) : two g 0 a = g a 0 := by
  simp [two,jump]

namespace Potential
variable (h : Potential G)
include h

theorem move_one_zero (w a x : ℕ) : actOne G w a 0 x = actOne G w a x 0 :=
  h.one_right w a 0 x

theorem move_two_zero (w a b : ℕ) :
    actTwo G w 0 a b = actTwo G w a 0 b := by
  have e : (fun i j => actOne G i 0 j b) = (fun i j => G i j 0 b) := by
    funext i j
    rw [actOne,actZero,h.left]
  rw [actTwo,actTwo,actZero,e]
  rfl

theorem word_start_zero (a b c : ℕ) :
    word G 0 a b c = word G a 0 b c := by
  simp only [word,actThree,h.move_two_zero]

theorem word_next_zero (a b c : ℕ) :
    word G a 0 b c = word G a b 0 c := by
  have e : (fun i j => actTwo G i a 0 j) = (fun i j => actOne G i a j 0) := by
    funext i j
    rw [actTwo,actZero,h.move_one_zero]
  rw [word,word,actThree,actThree,actZero,e]
  rfl

theorem end_zero (a b r : ℕ) :
    nested (word G) a b r 0 = word G a b r 0 - word G a b 0 r := by
  simp only [nested,h.word_start_zero,h.word_next_zero]
  ring

theorem zero_moment (a b r : ℕ) :
    2 * nested (word G) a b r 0 =
      pair r r (fun i j => output (delta G) i j b a) := by
  rw [h.end_zero]
  simp only [word,actThree,← h.two_delta]
  rw [actZero,two_eq,add_zero,antisym]
  ring

theorem closed_initial (c : ClosedEq (delta G)) (r b a : ℕ) :
    pair r r (fun i j => output (delta G) i j b a) = 0 := by
  rw [← h.zero_moment,h.closed_iff.mp c,mul_zero]

end Potential

#print axioms TasakaFour.Column.Curvature.Potential.end_zero
#print axioms TasakaFour.Column.Curvature.Potential.zero_moment
#print axioms TasakaFour.Column.Curvature.Potential.closed_initial
end
end TasakaFour.Column.Curvature
