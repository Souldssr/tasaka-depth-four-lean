import FourRimRead

/-! # Squares on the two progressions needed to count the faces -/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
variable {A B C D : ℕ}
open BrownThree


def descendingSquares (a b r : ℕ) := ∑ i ∈ Finset.range r, (b-a*i)^2

theorem squares_asc (r : ℕ) :
    6 * (∑ i ∈ Finset.range r, (i+1)^2) = r*(r+1)*(2*r+1) := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    nlinarith only [ih]

theorem squares_offset (r : ℕ) :
    6 * (∑ i ∈ Finset.range r, ((i+3)^2+3)) + 30 =
      (r+2)*(r+3)*(2*r+5) + 18*r := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    nlinarith only [ih]

theorem descending_step (a b r : ℕ) :
    descendingSquares a b (r+1) = b^2 + descendingSquares a (b-a) r := by
  rw [descendingSquares,sum_range_succ',descendingSquares,add_comm]
  simp only [mul_zero,tsub_zero]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [mul_add,mul_one,add_comm (a*i),Nat.sub_sub]

theorem descending_zero (a r : ℕ) : descendingSquares a 0 r = 0 := by
  simp [descendingSquares]

theorem squares_three (b r : ℕ) :
    18*descendingSquares 3 b r ≤ b*(b+3)*(2*b+3)+2 := by
  induction r generalizing b with
  | zero => simp [descendingSquares]
  | succ r ih =>
    rw [descending_step]
    by_cases h : b<3
    · rw [show b-3=0 by omega,descending_zero]
      interval_cases b <;> decide
    obtain ⟨c,rfl⟩ : ∃ c, b=c+3 := ⟨b-3,by omega⟩
    rw [Nat.add_sub_cancel]
    nlinarith only [ih c]

theorem squares_eight (b r : ℕ) (h : b ≤ 8*r) :
    b*(b+8)*(2*b+8) ≤ 48*descendingSquares 8 b r + 48 := by
  induction r generalizing b with
  | zero => rw [show b=0 by omega]; simp
  | succ r ih =>
    rw [descending_step]
    by_cases t : b<8
    · rw [show b-8=0 by omega,descending_zero]
      interval_cases b <;> decide
    obtain ⟨c,rfl⟩ : ∃ c, b=c+8 := ⟨b-8,by omega⟩
    rw [Nat.add_sub_cancel]
    nlinarith only [ih c (by omega)]

theorem quarter_le (w : ℕ) : 4*quarterSq w ≤ w^2 := by unfold quarterSq; omega
theorem quarter_ge (w : ℕ) : w^2 ≤ 4*quarterSq w + 1 := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    rcases w with _|_|w
    · decide
    · decide
    rw [quarter_step]
    nlinarith only [ih w (by omega)]

#print axioms TasakaFour.Column.Recovery.squares_three
#print axioms TasakaFour.Column.Recovery.squares_eight


end
end TasakaFour.Column.Recovery
