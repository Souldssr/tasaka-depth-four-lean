import FourSquareInside

/-! # Divided powers including the constant term -/
namespace TasakaFour.Column.Square
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series
variable {n b r a i j k l : ℕ} {F G : Tensor} {P : Triple.Form}

def mono (i : ℕ) (x : ℚ) : ℚ := x^(2*i) / (2*i).factorial

@[simp] theorem mono_zero (x : ℚ) : mono 0 x = 1 := by simp [mono]

theorem mono_succ (i : ℕ) (x : ℚ) : mono (i+1) x = divided i x := by
  rw [mono,divided,atom,show 2*(i+1)=2+2*i by omega,pow_add,mul_div_assoc]
  unfold scale
  rw [show 2+2*i=2*(i+1) by omega]

theorem mono_neg (i : ℕ) (x : ℚ) : mono i (-x) = mono i x := by
  rw [mono,mono,pow_mul,pow_mul,neg_sq]

theorem mono_add (m : ℕ) (x u : ℚ) :
    (mono m (x+u)+mono m (x-u))/2 =
      ∑ i ∈ range (m+1), mono i u * mono (m-i) x := by
  cases m with
  | zero => simp
  | succ m =>
    rw [sum_range_succ,sum_range_succ']
    simp only [Nat.sub_zero,Nat.sub_self,mono_zero,mono_succ,one_mul,mul_one,Nat.succ_sub_succ_eq_sub]
    have v : (∑ i ∈ range m, divided i u * mono (m-i) x) =
        x^2*u^2 * ∑ t ∈ range m, atom t x * atom (m-1-t) u := by
      conv_lhs => rw [← sum_range_reflect _ m]
      rw [mul_sum]
      apply sum_congr rfl
      intro t ht
      have := mem_range.mp ht
      rw [show m-(m-1-t)=t+1 by omega,mono_succ,divided,divided]
      ring
    rw [v]
    linear_combination divide_add m x u

theorem mono_coeff (i j : ℕ) (x : ℚ) :
    mono (i+j) x * coeff (i+j) i = mono i x * mono j x := by
  have c : coeff (i+j) i * ((2*i).factorial : ℚ) * (2*j).factorial =
      ((2*(i+j)).factorial : ℚ) := by
    unfold coeff
    rw [mul_add,add_comm (2*i),mul_right_comm]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial (2*j) (2*i)
  have a : ((2*i).factorial : ℚ) ≠ 0 := by positivity
  have b : ((2*j).factorial : ℚ) ≠ 0 := by positivity
  have d : ((2*(i+j)).factorial : ℚ) ≠ 0 := by positivity
  unfold mono
  field_simp
  rw [show x^(2*(i+j))=x^(2*i)*x^(2*j) by rw [mul_add,pow_add]]
  linear_combination x^(2*i)*x^(2*j)*c

#print axioms TasakaFour.Column.Square.mono_add
#print axioms TasakaFour.Column.Square.mono_coeff
end
end TasakaFour.Column.Square
