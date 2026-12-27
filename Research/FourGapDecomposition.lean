import FourRunInsert

/-! # The first face after subtracting the two forced contributions -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {A B C D m d r k : ℕ}

def carried (q : Rows n) (m : ℕ) := increment (transport q m)

def remainderAt (q : Rows n) (A : ℕ) : Triple.Form := fun i j k =>
  values q A i j k - carried q (A+1) i j k -
    insertOne (increment (corrected q (A+1))) i j k

namespace HighThird
variable (h : HighThird q (m+1)) (u : Link q (m+1))

include h in
theorem carried_left (x y z : ℕ) : carried q m x y z = carried q m y x z := by
  cases x <;> cases y <;> simp only [carried,increment,transport,mul_zero]
  rw [h.side]
  ring

include h u
theorem carried_right (x y z : ℕ) : carried q m x y z = carried q m x z y := by
  cases x with
  | zero => rfl
  | succ i => rw [carried,increment,increment,h.transport_sym u]

theorem carried_run (a x y : ℕ) :
    threeRun (carried q m) a x y = carried q m a x y :=
  run_inc (h.carried_right u) h.carried_left _ _ _

end HighThird

theorem carried_value (u : HighThird.Link q (m+1)) (i j k : ℕ) :
    carried q m (i+1) (j+1) (k+1) =
    bin (i+1) i * (bin (j+1) j * (bin (k+1) k * values q i j k (m+2))) := by
  rw [carried,increment,HighThird.transport_formula u]

namespace HighThird
variable (h : HighThird q (A+2)) (u : Link q (A+2)) (p : Peaks q A (A+1) (A+2) (A+3))
include h u p

theorem remaining (a x y : ℕ) :
    threeRun (remainderAt q A) a x y =
      -two (increment (corrected q (A+1)) x) a y -
       two (increment (corrected q (A+1)) y) a x := by
  unfold remainderAt
  rw [run_sub,run_sub,first_at_gap h.eqn p,h.carried_run u,run_insert]
  cases a <;> simp only [carried,increment,corrected] <;> ring

theorem first_decomposition (v : ThirdEven q (A+1)) : Triple.Full (remainderAt q A) := by
  have t := (h.corrected_binary u).mpr v
  have w (x a y : ℕ) : two (increment (corrected q (A+1)) x) a y = 0 := by
    cases x with
    | zero => simp [two,jump,increment]
    | succ i =>
      simpa only [two,jump,increment,mul_sub,Finset.mul_sum,mul_add,
        mul_assoc,mul_left_comm,mul_comm,mul_zero,zero_mul] using
          congrArg (fun z => bin (i+1) i * z) (t i a y)
  intro a b c
  change threeRun (remainderAt q A) a c b = 0
  rw [h.remaining u p,w,w,neg_zero,sub_zero]

end HighThird

#print axioms TasakaFour.Column.Curvature.carried_value
#print axioms TasakaFour.Column.Curvature.HighThird.remaining
#print axioms TasakaFour.Column.Curvature.HighThird.first_decomposition
end
end TasakaFour.Column.Curvature
