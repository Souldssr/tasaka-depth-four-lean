import FourSquareBottomLaw

/-! # The correction to the binary equation one step below the third maximum -/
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

def transport (q : Rows n) (m x : ℕ) : Slice
  | 0, _ => 0
  | a+1, d => bin (a+1) a * values q x a (m+1) d

def corrected (q : Rows n) (m x : ℕ) : Slice := fun a d =>
  values q x m a d - transport q m x a d

namespace HighThird
variable (h : HighThird q (m+1)) (u : Link q (m+1))

include u in
theorem transport_formula (x a d : ℕ) :
    transport q m x (a+1) (d+1) =
      bin (a+1) a * (bin (d+1) d * values q x a d (m+2)) := by
  rw [transport,u]

include h u

theorem transport_sym (x a d : ℕ) : transport q m x a d = transport q m x d a := by
  cases a <;> cases d
  · rfl
  · rw [transport,transport,end_zero h.eqn,mul_zero]
  · rw [transport,transport,end_zero h.eqn,mul_zero]
  rw [transport_formula u,transport_formula u,h.upper]
  ring

theorem corrected_eq (x a d : ℕ) :
    two (corrected q m x) a d = lowerSum (level (sideDiff q m) d) a x := by
  have e := move_all (equation_of_column h.eqn) (unbounded_box q) a x m d
  have w : jump a m (fun i j => values q x i j d) = -transport q m x d a := by
    rw [h.transport_sym u x d a]
    cases a with
    | zero => simp [jump,transport]
    | succ a =>
      rw [jump_edge (fun i j => values q x i j d) m a
        (fun i j t => (h.out _ _ _ _ (by omega)).trans (h.out _ _ _ _ (by omega)).symm),
        h.out x (m+1) a d (by omega),zero_sub,mul_neg,transport]
  have v : jump a d (transport q m x) = 0 :=
    jump_vanish fun i j _ => h.transport_sym u x i j
  rw [w,neg_jump a x] at e
  unfold corrected
  rw [two,jump_sub,v,sub_zero]
  unfold level sideDiff third
  linear_combination e

theorem corrected_binary : (∀ x a d, two (corrected q m x) a d = 0) ↔ ThirdEven q m := by
  constructor
  · intro z i j d
    refine jump_detect (fun x y => values q x y m d) (i+j) ?_ i j rfl
    intro a x _
    rw [neg_jump]
    change -lowerSum (level (sideDiff q m) d) a x = 0
    rw [← h.corrected_eq u,z,neg_zero]
  intro s x a d
  rw [h.corrected_eq u]
  apply sum_eq_zero
  intro i _
  rw [level,sideDiff,s i _ d,sub_self,mul_zero]

end HighThird

#print axioms TasakaFour.Column.Curvature.HighThird.transport_sym
#print axioms TasakaFour.Column.Curvature.HighThird.corrected_eq
#print axioms TasakaFour.Column.Curvature.HighThird.corrected_binary
end
end TasakaFour.Column.Curvature
