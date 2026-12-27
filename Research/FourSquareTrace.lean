import FourSquareTensor

/-! # Pulling back along (u,u+x) and retaining the even part in u -/
namespace TasakaFour.Column.Square
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series
variable {n b r a i j k l : ℕ} {F G : Tensor} {P : Triple.Form}

def coeff (a i : ℕ) : ℚ := (2*a).choose (2*i)

def mix (G : Tensor) (a : ℕ) : Triple.Form := fun x y z =>
  ∑ i ∈ range (a+1), coeff a i * G i (a+x-i) y z

def trace (G : Tensor) (a : ℕ) : Triple.Form := fun x y z =>
  mix G a x y z + mix G a y z x + mix G a z x y

def fullSum (g : Slice) (a x : ℕ) :=
  ∑ i ∈ range (a+1), bin a i * g i (a+x-i)

theorem full_eq (g : Slice) (a x : ℕ) :
    fullSum g a x = lowerSum g a x + g a x := by
  rw [fullSum,sum_range_succ,lowerSum,show a+x-a=x by omega]
  simp [bin]

theorem shear_full (h : Jacobi P) (x y a : ℕ) :
    shear P x y a = fullSum (fun i j => P i j x) a y -
      fullSum (fun i j => P i j y) a x := by
  rw [full_eq,full_eq]
  linear_combination shear_diff h x y a + h.cycle x y a - h.swap y a x

theorem mix_succ (G : Tensor) (a x y z : ℕ) :
    mix G (a+1) (x+1) y z = G 0 (a+x+2) y z + fullSum (fun i j => G (i+1) (j+1) y z) a x := by
  rw [mix,sum_range_succ',fullSum,add_comm _ (coeff _ _ * _),Nat.sub_zero,
    show a+1+(x+1)=a+x+2 by omega,show coeff (a+1) 0=1 by simp [coeff],one_mul]
  congr 1
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show a+x+2-(i+1)=a+x-i+1 by omega]
  rfl

theorem mix_zero (h : System n F) (b a y z : ℕ) : mix (tensor F b) a 0 y z = 0 := by
  apply neg_eq_self.mp
  unfold mix
  conv_lhs => rw [← sum_range_reflect _ (a+1),← sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  have c : coeff a (a-i) = coeff a i := by
    unfold coeff
    rw [show 2*(a-i)=2*a-2*i by omega,Nat.choose_symm (by omega : 2*i≤2*a)]
  rw [Nat.add_sub_cancel,c,Nat.add_zero,show a-(a-i)=i by omega,skew h b (a-i) i,
    mul_neg,neg_neg]

theorem mix_last (h : System n F) (b a x y z : ℕ) :
    mix (tensor F b) a x y z = -mix (tensor F b) a x z y := by
  rw [mix,mix,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [exchange,skew h b y z,exchange,mul_neg]

theorem trace_zero (h : System n F) (b x y z : ℕ) : trace (tensor F b) 0 x y z = 0 := by
  simp only [trace,mix,sum_range_one,show coeff 0 0=1 by simp [coeff],one_mul,zero_add,
    Nat.sub_zero,skew h b 0]
  linear_combination -bianchi h b x y z 0 + (congrArg (· + (0:ℚ)) (exchange F b x y z 0)) +
    (congrArg (· + (0:ℚ)) (exchange F b y z x 0)) + (congrArg (· + (0:ℚ)) (exchange F b z x y 0))

#print axioms TasakaFour.Column.Square.mix_zero
#print axioms TasakaFour.Column.Square.trace_zero
end
end TasakaFour.Column.Square
