import FourSquareTrace

/-! # The positive-index terms and the terms on a coordinate face -/
namespace TasakaFour.Column.Square
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series
variable {n b r a i j k l : ℕ} {F G : Tensor} {P : Triple.Form}

theorem trace_cycle (G : Tensor) (a x y z : ℕ) :
    trace G a x y z = trace G a y z x := by
  unfold trace
  ring

theorem mix_axis (F : Tensor) (b a x y : ℕ) :
    mix (tensor F b) (a+1) (x+1) (y+1) 0 =
      fullSum (fun i j => first F i j y b) a x := by
  rw [mix_succ]
  simp only [tensor,extend,sub_zero,add_zero,zero_add]

theorem trace_axis (h : System n F) (b a x y : ℕ) :
    trace (tensor F b) (a+1) (x+1) (y+1) 0 = -output F x y a b := by
  rw [trace,mix_zero h,mix_axis,mix_last h b _ _ 0,mix_axis]
  change _ = -shear (stage F b) x y a
  rw [shear_full (stage_jacobi h.sym h.jac b)]
  simp only [stage]
  ring

theorem full_diff (f g : Slice) (a x : ℕ) :
    fullSum (fun i j => f i j - g i j) a x = fullSum f a x - fullSum g a x := by
  simp only [fullSum,mul_sub,sum_sub_distrib]

theorem full_transport (f : Slice) (a b x : ℕ) :
    fullSum (fun i j => f j (i+b+1)) a x =
    lowerSum (fun i j => f (x+i+1) j) a b + f x (a+b+1) := by
  rw [full_eq,lowerSum,lowerSum]
  congr 1
  conv_lhs => rw [← sum_range_reflect _ a]
  apply sum_congr rfl
  intro i hi
  have c := mem_range.mp hi
  rw [bin_rev a i c,show a+x-(a-1-i)=x+i+1 by omega,show a-1-i+b+1=a+b-i by omega]

theorem full_transport' (f : Slice) (s : ∀ i j, f i j = f j i) (a b x : ℕ) :
    fullSum (fun i j => f i (j+b+1) - f j (i+b+1)) a x =
    two (fun i j => f (x+i+1) j) a b - f x (a+b+1) := by
  rw [full_diff,full_transport f,full_eq,s a (x+b+1)]
  have e (g : Slice) : jump a b g =
      lowerSum (fun i j => g j i) a b - lowerSum g a b := by
    simp only [lowerSum,jump,mul_sub,sum_sub_distrib]
  rw [two,e]
  have v : lowerSum (fun i j => f i (j+b+1)) a x =
      lowerSum (fun i j => f (x+j+1) i) a b := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    dsimp only
    rw [s i,show a+x-i+b+1=x+(a+b-i)+1 by omega]
  rw [v]
  ring

theorem mix_inside (h : System n F) (b a x y z : ℕ) :
    mix (tensor F b) (a+1) (x+1) (y+1) (z+1) =
      -first F y z (x+a+1) b +
      (fullSum (fun i j => F i j y (z+b+1)) a x -
       fullSum (fun i j => F i j z (y+b+1)) a x) +
      (two (fun i j => F y z (x+i+1) j) a b - F y z x (a+b+1)) := by
  rw [mix_succ,show a+x+2=(x+a+1)+1 by omega]
  have v (f g : Slice) :
      fullSum (fun i j => f i j + g i j) a x = fullSum f a x + fullSum g a x := by
    simp only [fullSum,mul_add,sum_add_distrib]
  simp only [tensor,extend,zero_sub,zero_add,sub_zero,add_sub_assoc]
  rw [v,full_diff,full_transport' _ (h.sym y z)]
  ring

#print axioms TasakaFour.Column.Square.trace_axis
#print axioms TasakaFour.Column.Square.mix_inside
end
end TasakaFour.Column.Square
