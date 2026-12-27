import FourSquarePlane

/-! # Even translation in two slots of a homogeneous polynomial -/
namespace TasakaFour.Column.Square
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series
variable {n b r a i j k l : ℕ} {F G : Tensor} {P : Triple.Form}

theorem sum_corner (d : ℕ) (f : ℕ → ℕ → ℚ) :
    (∑ a ∈ range (d+1), ∑ i ∈ range (a+1), f i a) =
     ∑ i ∈ range (d+1), ∑ p ∈ range (d-i+1), f i (i+p) := by
  conv_lhs => rw [← sum_range_reflect _ (d+1)]
  rw [Nat.add_sub_cancel,sum_triangle]
  apply sum_congr rfl
  intro i hi
  conv_lhs => rw [← sum_range_reflect _ (d-i+1)]
  apply sum_congr rfl
  intro p hp
  have := mem_range.mp hi
  have := mem_range.mp hp
  rw [show d-(d-i+1-1-p)=i+p by omega]

def band (d : ℕ) (g : Slice) (u x : ℚ) :=
  ∑ i ∈ range (d+1), ∑ j ∈ range (d-i+1), g i j * mono i u * mono j x

theorem band_shift (g : Slice) (d : ℕ) (u x : ℚ) :
    (band d g u (x+u) + band d g u (x-u))/2 =
    band d (fun a j => ∑ i ∈ range (a+1), coeff a i * g i (a+j-i)) u x := by
  simp only [band,← sum_add_distrib,sum_div,← mul_add,mul_div_assoc,mono_add,
    mul_sum,sum_mul]
  conv_rhs =>
    arg 2
    ext a
    rw [sum_comm]
  rw [sum_corner]
  apply sum_congr rfl
  intro i hi
  rw [sum_corner]
  apply sum_congr rfl
  intro p hp
  have := mem_range.mp hi
  have := mem_range.mp hp
  rw [show d-(i+p)=d-i-p by omega]
  apply sum_congr rfl
  intro j hj
  rw [show i+p+j-i=p+j by omega,show p+j-p=j by omega]
  have e := mono_coeff i p u
  linear_combination -(g i (p+j) * mono j x)*e

#print axioms TasakaFour.Column.Square.band_shift
end
end TasakaFour.Column.Square
