import FourTopSystem

/-!
# Encoding the two diagonals

The first encoding retains the two positive powers in each slot. The
second removes them. Keeping the factorials of the original powers
makes the triangular transform the adjoint of substitution.
-/
namespace TasakaFour.Column.FaceConditions
noncomputable section
open Finset Moments
variable {s r i j : ℕ} {w f : Slice}


def encode (s : ℕ) (f : Slice) (x y : ℚ) :=
  ∑ i ∈ range (s+1), f i (s-i) / (scale i * scale (s-i)) *
    (x^(2*(i+1)) * y^(2*(s-i+1)))

theorem encode_rev (s : ℕ) (f : Slice) (x y : ℚ) :
    encode s f y x = encode s (fun i j => f j i) x y := by
  unfold encode
  rw [← sum_range_reflect _ (s+1)]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show s+1-1-i=s-i by omega,show s-(s-i)=i by omega,mul_comm (scale _)]
  ring

theorem encode_skew (s : ℕ) (g : Slice) (x y : ℚ) :
    x^2*y^2*Period.form s g x y = encode s (fun i j => g i j - g j i) x y := by
  rw [Period.form,← sum_range_reflect _ (s+1),mul_sum,encode]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show s+1-1-i=s-i by omega,show s-(s-i)=i by omega,reflectPair,
    show 2*(i+1)=2*i+2 by omega,show 2*(s-i+1)=2*(s-i)+2 by omega,
    pow_add x,pow_add y]
  ring

theorem encode_jump (s : ℕ) (g : Slice) (x y : ℚ) :
    y^2*Period.shift s g x y = encode s (fun i j => jump j i g) x y := by
  rw [Period.expand,encode,sum_range_succ _ s]
  have z (i : ℕ) : jump 0 i g=0 := by simp [jump]
  rw [Nat.sub_self,z,zero_div,zero_mul,add_zero,mul_sum]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have ij : i+(r-i)=r := by omega
  rw [Period.coeff_jump g ij,show r+1-i=r-i+1 by omega,mul_comm (scale (r-i+1)),
    show 2*(r-i+1+1)=2*(r-i+1)+2 by omega,pow_add y]
  ring

theorem encode_two (h : ∀ i j, two w i j = 0) (s : ℕ) (x y : ℚ) :
    y^2*Period.shift s w x y = -encode s w x y := by
  rw [encode_jump,encode,encode,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [show jump (s-i) i w = -w i (s-i) from eq_neg_of_add_eq_zero_right (h _ _)]
  ring

theorem binary_lift (h : ∀ i j, two w i j = 0) (s : ℕ) (x y : ℚ) :
    x^2*y^2*Period.form s w x y =
      x^2 * Period.shift s w y x - y^2 * Period.shift s w x y := by
  rw [encode_skew,encode_two h,encode_two h,encode_rev s w x y]
  simp only [encode,← sum_neg_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

def halves (f : Slice) : Slice := fun i j => f i j / 2

theorem halves_eq (h : ∀ i j, f i j = -f j i) (i j : ℕ) :
    halves f i j - halves f j i = f i j := by
  unfold halves
  linear_combination -(h i j)/2

theorem halves_jump (h : ∀ i j, f i j = -f j i) (i j : ℕ) :
    jump i j (halves f) = -lowerSum f i j := by
  rw [jump,lowerSum,← sum_neg_distrib]
  apply sum_congr rfl
  intro k _
  rw [halves_eq h,h (i+j-k) k]
  ring

theorem halves_encode (h : ∀ i j, f i j = -f j i) (s : ℕ) (x y : ℚ) :
    x^2*y^2*Period.form s (halves f) x y = encode s f x y := by
  rw [encode_skew,show (fun i j => halves f i j-halves f j i) = f from
    funext fun i => funext fun j => halves_eq h i j]

theorem halves_sum (h : ∀ i j, f i j = -f j i) (s : ℕ) (x y : ℚ) :
    y^2*Period.shift s (halves f) x y = -encode s (fun i j => lowerSum f j i) x y := by
  simp only [encode_jump,halves_jump h,encode,neg_div,neg_mul,sum_neg_distrib]

theorem shift_two (h : ∀ i j, two w i j = 0) (r : ℕ) (x y : ℚ) :
    2*Period.shift (r+1) w x y =
      -encode r (fun i j => w i (j+1) / bin (j+1) j) x y := by
  rw [Period.expand,encode,mul_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  let j := r-i
  have e : i+j=r := by unfold j; omega
  have t : jump (j+1) i w = -w i (j+1) := eq_neg_of_add_eq_zero_right (h _ _)
  rw [Period.coeff_jump w e,t,show r+1-i=j+1 by omega]
  change 2 * (-w i (j+1) / (scale (j+1) * scale i) * _) =
    -(w i (j+1) / bin (j+1) j / (scale i * scale j) * _)
  have hj : scale (j+1) = 2 * bin (j+1) j * scale j := by
    linear_combination -2 * bin_adjacent j
  rw [hj]
  ring

#print axioms TasakaFour.Column.FaceConditions.binary_lift
#print axioms TasakaFour.Column.FaceConditions.shift_two

end
end TasakaFour.Column.FaceConditions
