import FourReadingDiff

/-! # Divided-power expansion of the translated triangle -/
namespace TasakaFour.Column.Pentagon
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series Square
variable {f g : Bi} {a b s t : ℚ}
variable {F G : Tensor} {n i j k l r d : ℕ}

theorem four_plus (d : ℕ) (F G : Tensor) (a b c w : ℚ) :
    four d (fun i j k l => F i j k l + G i j k l) a b c w =
    four d F a b c w + four d G a b c w := by
  simp only [four,tri,pile,add_mul,sum_add_distrib]

theorem four_minus (d : ℕ) (F G : Tensor) (a b c w : ℚ) :
    four d (fun i j k l => F i j k l - G i j k l) a b c w =
    four d F a b c w - four d G a b c w := by
  simp only [four,tri,pile,sub_mul,sum_sub_distrib]

theorem spread (G : Tensor) (d : ℕ) (t a b c w : ℚ) :
    (four d G (a+t) b c w + four d G (a-t) b c w)/2 =
      ∑ r ∈ range (d+1), four (d-r) (fun i => G (r+i)) a b c w * mono r t := by
  rw [four,four,← sum_add_distrib,sum_div]
  simp only [← mul_add,mul_div_assoc,mono_add,mul_sum]
  rw [sum_corner]
  apply sum_congr rfl
  intro r hr
  rw [four,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [show d-(r+i)=d-r-i by omega,show r+i-r=i by omega]
  ring

theorem at_side (d : ℕ) (P : Triple.Form) (a b c w : ℚ) :
    four d (fun i j k l => if j=0 then P i k l else 0) a b c w = tri d P a c w := by
  rw [four_front,four,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp only [ite_true,mono_zero,Nat.sub_zero,mul_one]
  intro i _ ne
  simp [tri,pile,ne]

theorem shift_formula (G : Tensor) (d : ℕ) (t a b c w : ℚ) :
    ∑ r ∈ range (d+1), four (d-r) (oneShift G r) a b c w * mono r t =
    (four d G (a+t) b c w + four d G (a-t) b c w)/2 +
    (four d G t (a+t) c w + four d G t (a-t) c w)/2 - four d G t a c w := by
  rw [spread,four_shift]
  conv_rhs =>
    arg 1
    arg 2
    rw [four]
  conv_rhs =>
    arg 2
    rw [four]
  rw [← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro r _
  have e := four_plus (d-r) (fun i => G (r+i))
    (fun i j k l => if j=0 then Square.mix G r i k l - G r i k l else 0) a b c w
  rw [at_side (P:=fun i k l => Square.mix G r i k l - G r i k l)] at e
  have u : tri (d-r) (fun i k l => Square.mix G r i k l - G r i k l) a c w =
      tri (d-r) (Square.mix G r) a c w - tri (d-r) (G r) a c w := by
    simp only [tri,pile,sub_mul,sum_sub_distrib]
  rw [u] at e
  unfold oneShift
  rw [e]
  ring

#print axioms TasakaFour.Column.Pentagon.shift_formula
end
end TasakaFour.Column.Pentagon
