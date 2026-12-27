import FourPentagonRead

/-! # Coefficients of one shift and of its opposite -/
namespace TasakaFour.Column.Pentagon
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series Square
variable {f g : Bi} {a b s t : ℚ}
variable {F G : Tensor} {n i j k l r d : ℕ}

theorem front (h : System n F) (i j k l : ℕ) : positive F i j k l = -positive F j i k l := by
  cases i <;> cases j <;> cases k <;> cases l <;> simp only [positive,neg_zero]
  exact (h.jac _).swap _ _ _

theorem back (h : System n F) (i j k l : ℕ) : positive F i j k l = positive F i j l k := by
  cases i <;> cases j <;> cases k <;> cases l <;> simp only [positive]
  exact h.sym _ _ _ _

theorem three (h : System n F) (i j k l : ℕ) :
    positive F i j k l - positive F i l k j = -positive F j l k i := by
  rw [back h i j,back h i l,back h j l]
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp only [positive,sub_zero,neg_zero]
  rename_i a b c d
  linear_combination (h.jac c).cycle a b d - (h.jac c).swap d a b

def oneShift (G : Tensor) (r : ℕ) : Tensor := fun i j k l =>
  G (r+i) j k l + if j=0 then Square.mix G r i k l - G r i k l else 0

def doubleShift (G : Tensor) (r : ℕ) : Tensor := fun i j k l =>
  oneShift G r i j k l + oneShift G r j i k l

def together (G : Tensor) (r : ℕ) : Tensor := fun i j k l =>
  doubleShift G r i j k l + doubleShift G r k l i j

theorem opening (h : System n F) (r i j k l : ℕ) :
    oneShift (positive F) r i j k l - oneShift (positive F) r i l k j =
    -positive F j l k (r+i) +
      (if j=0 then Square.mix (positive F) r i k l - positive F r i k l else 0) -
      (if l=0 then Square.mix (positive F) r i k j - positive F r i k j else 0) := by
  unfold oneShift
  linear_combination three h (r+i) j k l

theorem double_last (h : System n F) (r i j k l : ℕ) :
    oneShift (positive F) r i j k l = oneShift (positive F) r i j l k := by
  have e : Square.mix (positive F) r i k l = Square.mix (positive F) r i l k := by
    unfold Square.mix
    apply sum_congr rfl
    intro p _
    rw [back h]
  rw [oneShift,oneShift,back h _ j,back h r i,e]

theorem early (h : System n F) (r i j k : ℕ) :
    Square.mix (positive F) (r+1) i j k - Square.mix (positive F) (r+1) j i k =
    -Square.extend F r i j k 0 := by
  have u (a b c : ℕ) : Square.mix (positive F) (r+1) a b c =
      Square.mix (positive F) (r+1) a c b := by
    unfold Square.mix
    apply sum_congr rfl
    intro p _
    rw [back h]
  have z (x y : ℕ) : Square.mix (positive F) (r+1) 0 x y = 0 := by
    apply neg_eq_self.mp
    unfold Square.mix
    conv_lhs => rw [← sum_range_reflect _ (r+1+1),← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    have e : coeff (r+1) (r+1-i) = coeff (r+1) i := by
      unfold coeff
      rw [show 2*(r+1-i)=2*(r+1)-2*i by omega,Nat.choose_symm (by omega : 2*i≤2*(r+1))]
    rw [Nat.add_sub_cancel,e,Nat.add_zero,show r+1-(r+1-i)=i by omega,front h _ i,mul_neg,neg_neg]
  have t (x y : ℕ) : Square.mix (positive F) (r+1) x 0 y = 0 := by
    simp [Square.mix,positive]
  cases i <;> cases j <;> cases k <;>
    simp only [z,t,show ∀ i j, Square.mix (positive F) (r+1) i j 0 = 0 from
      fun i j => (u i j _).trans (t _ _),Square.extend,sub_zero,neg_zero]
  rename_i a b c
  change _ = -shear (fun i j k => F i j k c) a b r
  rw [shear_full (h.jac c),mix_succ,mix_succ]
  simp only [positive,zero_add]
  ring

#print axioms TasakaFour.Column.Pentagon.opening
#print axioms TasakaFour.Column.Pentagon.early
end
end TasakaFour.Column.Pentagon
