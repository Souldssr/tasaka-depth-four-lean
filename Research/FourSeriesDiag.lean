import FourSeriesMark

/-! # From the binomial action on a triangular slice to divided powers -/
namespace TasakaFour.Column.Series
noncomputable section
open Finset BrownThree Moments
open TasakaFour.SliceForm (Binary Hom Parity ZeroTrace slide)
variable {s n r k : ℕ} {p : Binary}
open FaceConditions Recovery
variable {F : Triple.Form}

def diag (F : Triple.Form) (s r : ℕ) : Binary :=
  Period.form r (halves (level F (s-r)))

def interleave (F : Triple.Form) (s : ℕ) : ℕ → Binary
  | 0 => fun _ _ => 0
  | r+1 => encode r (fun i j => F i (s-r) j)

theorem rise_diag (F : Triple.Form) (s r : ℕ) (x y : ℚ) :
    2*rise 0 (diag F s r) x y = -Period.shift r (halves (level F (s-r))) y x := by
  rw [rise_zero,diag,Period.shift,add_comm y x,show y-x= -(x-y) by ring,
    neg_sq,Period.evenX,Period.skew _ _ (x+y) x,Period.skew _ _ (x-y) x,
    Period.skew _ _ y x]
  ring

theorem sum_triangle (n : ℕ) (a : ℕ → ℕ → ℚ) :
    (∑ i ∈ range (n+1), ∑ j ∈ range (n-i+1), a i j) =
     ∑ j ∈ range (n+1), ∑ i ∈ range (n-j+1), a i j := by
  have f (u : ℕ) (h : u ∈ range (n+1)) :
      (range (n+1)).filter (fun v => u+v≤n) = range (n-u+1) := by
    have := mem_range.mp h
    ext v
    simp only [mem_range,mem_filter]
    omega
  calc
    _ = ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), if i+j≤n then a i j else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter,f i hi]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      simp_rw [add_comm _ i]
      rw [← sum_filter,f i hi]

theorem bin_ratio (a u : ℕ) (h : u≤a) :
    bin (a+1) (a-u) / scale (a+1) = 1 / (scale u * scale (a-u)) := by
  unfold bin scale
  rw [Nat.cast_choose ℚ (show 2*(a-u+1)≤2*(a+1+1) by omega),
    show 2*(a+1+1)-2*(a-u+1)=2*(u+1) by omega]
  have z (n : ℕ) : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  field_simp

theorem lower_scaled (F : Triple.Form) (s r i : ℕ) (hi : i ≤ r) (hr : r+1 ≤ s) (x y : ℚ) :
    lowerSum (level F i) (r-i+1) (s-(r+1)) / (scale (r-i+1)*scale i) *
        (y^(2*(i+1))*x^(2*(r+1-i))) =
      ∑ j ∈ range (r-i+1), atom j x * (F (r-j-i) (s-(r-j)) i / (scale (r-j-i)*scale i) *
        (y^(2*(i+1))*x^(2*(r-j-i+1)))) := by
  rw [lowerSum,←sum_range_reflect _ (r-i+1),sum_div,sum_mul]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  have t := bin_ratio (r-i) j (by omega)
  rw [show r-i+1-1-j=r-i-j by omega,level,
    show r-i+1+(s-(r+1))-(r-i-j)=s-(r-j) by omega,← div_div,
    mul_div_right_comm,show 2*(r+1-i)=2*j+2*(r-j-i+1) by omega,pow_add x,
    atom,show r-j-i=r-i-j by omega]
  rw [t]
  ring

#print axioms TasakaFour.Column.Series.lower_scaled
end
end TasakaFour.Column.Series
