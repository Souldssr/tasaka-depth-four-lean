import FourShiftCoeffs

/-! # The difference of two opposite readings is the curvature tensor -/
namespace TasakaFour.Column.Pentagon
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series Square
variable {f g : Bi} {a b s t : ℚ}
variable {F G : Tensor} {n i j k l r d : ℕ}

def wall (F : Tensor) (r i j k l : ℕ) : ℚ :=
  if j=0 then Square.mix (positive F) r i k l - positive F r i k l else 0

theorem wall_last (h : System n F) (r i j k l : ℕ) :
    wall F r i j k l = wall F r i j l k := by
  have m := double_last h r i j k l
  rw [oneShift,oneShift,back h _ j] at m
  exact add_left_cancel m

theorem rim (h : System n F) (r i j k l : ℕ) :
    -positive F j l k (r+1+i) + wall F (r+1) j i k l - wall F (r+1) l i k j =
    -Square.extend F r j l k i := by
  cases i with
  | zero =>
    rw [Nat.add_zero,wall_last h _ j,wall_last h _ l,wall,wall,ite_eq_left rfl,ite_eq_left rfl,
      back h (r+1) j,back h (r+1) l]
    linear_combination early h r j l k - three h (r+1) j k l
  | succ i =>
    simp only [wall,ite_eq_right (Nat.succ_ne_zero _),add_zero,sub_zero]
    rw [show r+1+(i+1)=i+r+1+1 by omega]
    cases j <;> cases k <;> cases l <;> rfl

theorem diff (h : System n F) (r i j k l : ℕ) :
    together (positive F) (r+1) i j k l - together (positive F) (r+1) i l k j =
    tensor F r i k j l := by
  let X := oneShift (positive F) (r+1)
  have step (a b c d : ℕ) : X a b c d - X a d c b = -positive F b d c (r+1+a) +
      wall F (r+1) a b c d - wall F (r+1) a d c b := opening h _ _ _ _ _
  have e (a b c d : ℕ) : X a b c d = X a b d c := double_last h _ _ _ _ _
  change X i j k l + X j i k l + (X k l i j + X l k i j) -
    (X i l k j + X l i k j + (X k j i l + X j k i l)) = _
  rw [tensor,e j i k l,e j k i l,e l k i j,e l i k j]
  have v := step k l i j
  have u := step l k j i
  rw [front h l j] at v
  rw [front h k i] at u
  have w := step i j k l
  have f := step j i l k
  have r1 := rim h r i j k l
  have r2 := rim h r k j i l
  have r3 := rim h r j i l k
  have r4 := rim h r l i j k
  rw [wall_last h _ j i,wall_last h _ l i] at r1
  rw [wall_last h _ j k,wall_last h _ l k] at r2
  rw [wall_last h _ i j,wall_last h _ k j] at r3
  rw [wall_last h _ i l,wall_last h _ k l] at r4
  linear_combination w + v + f + u + r1 - r2 + r3 - r4

#print axioms TasakaFour.Column.Pentagon.diff
end
end TasakaFour.Column.Pentagon
