import FourShiftExpansion

/-! # Evaluating the opposite readings and taking their difference -/
namespace TasakaFour.Column.Pentagon
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series Square
variable {f g : Bi} {a b s t : ℚ}
variable {F G : Tensor} {n i j k l r d : ℕ}

theorem eval_shift (h : System n F) (t a b c d : ℚ) :
    reading n F t a b c d =
      ∑ r ∈ range (n+4+1), four (n+4-r) (doubleShift (positive F) r) a b c d * mono r t := by
  let Y := oneShift (positive F)
  have e (r : ℕ) : four (n+4-r) (doubleShift (positive F) r) a b c d =
      four (n+4-r) (Y r) a b c d + four (n+4-r) (Y r) b a c d := by
    rw [four_front _ (Y r) b a]
    exact four_plus _ _ _ _ _ _ _
  simp only [e,add_mul,sum_add_distrib]
  unfold Y
  rw [shift_formula,shift_formula]
  have s := (edge_end h c d).swap
  unfold reading pairShift triangle endPair base
  unfold endPair base at s
  rw [s a t,s b t]
  ring

def joint (n : ℕ) (F : Tensor) (t : ℚ) : Q4 := fun a b c d =>
  reading n F t a b c d + reading n F t c d a b

theorem together_eval (h : System n F) (t a b c d : ℚ) :
    joint n F t a b c d =
      ∑ r ∈ range (n+4+1), four (n+4-r) (together (positive F) r) a b c d * mono r t := by
  rw [joint,eval_shift h,eval_shift h,← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  rw [← add_mul,four_back _ _ c d a b,four_front _ _ c a b d,
    four_second _ _ a c b d]
  exact congrArg (· * mono r t) (four_plus _ _ _ _ _ _ _).symm

theorem diff_four (h : System n F) (u r : ℕ) (a b c d : ℚ) :
    four u (together (positive F) (r+1)) a b c d -
    four u (together (positive F) (r+1)) a d c b = four u (tensor F r) a c b d := by
  rw [four_back _ _ a d c b,four_second _ _ a c b d]
  rw [four_second _ (tensor F r) a c b d]
  rw [← four_minus]
  congr 1
  funext i j k l
  exact diff h _ _ _ _ _

theorem joint_diff (h : System n F) (t a b c d : ℚ) :
    joint n F t a b c d - joint n F t a d c b =
      ∑ r ∈ range (n+4), four (n+3-r) (tensor F r) a c b d * mono (r+1) t := by
  rw [together_eval h,together_eval h,← sum_sub_distrib,sum_range_succ']
  have z : together (positive F) 0 = 0 := by
    have o (x y z w : ℕ) :
        oneShift (positive F) 0 x y z w = positive F x y z w := by
      simp [oneShift,Square.mix,Square.coeff]
    funext i j k l
    simp only [together,doubleShift,o,Pi.zero_apply,front h j i,front h l k]
    ring
  have zero (r : ℕ) (a b c d : ℚ) : four r 0 a b c d = 0 := by simp [four,tri,pile]
  rw [z,zero,zero,sub_self,add_zero]
  apply sum_congr rfl
  intro r _
  rw [← sub_mul,show n+4-(r+1)=n+3-r by omega]
  exact congrArg (· * mono (r+1) t) (diff_four h _ _ _ _ _ _)

#print axioms TasakaFour.Column.Pentagon.eval_shift
#print axioms TasakaFour.Column.Pentagon.joint_diff
end
end TasakaFour.Column.Pentagon
