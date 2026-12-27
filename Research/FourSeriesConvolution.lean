import FourSeriesInvert

/-! # Evaluating the two convolutions on homogeneous diagonals -/
namespace TasakaFour.Column.Series
noncomputable section
open Finset BrownThree Moments
open TasakaFour.SliceForm (Binary Hom Parity ZeroTrace slide)
variable {s n r k : ℕ} {p : Binary}

def diagonal (w : Slice) (r : ℕ) : Binary := fun x y =>
  ∑ i ∈ range (r+1), w (r-i) i * (x^(2*(r-i))*y^(2*i))

theorem diag_rev (w : Slice) (r : ℕ) (x y : ℚ) :
    diagonal (transpose w) r x y = diagonal w r y x := by
  unfold diagonal
  conv_lhs => rw [← sum_range_reflect _ (r+1)]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [transpose,show r+1-1-i=r-i by omega,show r-(r-i)=i by omega,mul_comm (x^_)]

theorem diag_smooth (w : Slice) (r : ℕ) (x y : ℚ) :
    diagonal (smooth w) r x y =
      ∑ b ∈ range (r+1), atom b x * diagonal w (r-b) x y := by
  simp only [diagonal,smooth,sum_mul,mul_sum]
  rw [sum_triangle r (fun i b => w (r-i-b) i / scale b * (x^(2*(r-i))*y^(2*i)))]
  apply sum_congr rfl
  intro b hb
  have := mem_range.mp hb
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [atom,show r-i-b=r-b-i by omega,
    show 2*(r-i)=2*b+2*(r-b-i) by omega,pow_add]
  ring

theorem diag_second (w : Slice) (r : ℕ) (x y : ℚ) :
    diagonal (second w) r x y =
      ∑ b ∈ range (r+1), atom b y * diagonal w (r-b) x y := by
  rw [second,diag_rev,diag_smooth]
  simp_rw [diag_rev]

theorem diag_twice (w : Slice) (r : ℕ) (x y : ℚ) :
    diagonal (twice w) r x y =
      ∑ i ∈ range (r+1), mark (r-i) (diagonal w i) x y := by
  rw [twice,diag_smooth]
  simp only [diag_second,mul_sum,mark,weight,sum_mul]
  conv_rhs => rw [sum_triangle r (fun i b => atom b x * atom (r-i-b) y * diagonal w i x y)]
  apply sum_congr rfl
  intro b hb
  have := mem_range.mp hb
  conv_lhs => rw [← sum_range_reflect _ (r-b+1)]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show r-b+1-1-i=r-i-b by omega,show r-b-(r-i-b)=i by omega,mul_assoc]

#print axioms TasakaFour.Column.Series.diag_twice
end
end TasakaFour.Column.Series
