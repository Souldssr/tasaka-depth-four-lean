import FourFaceCut

/-! # One step below the top of a triangular binomial transform -/
namespace TasakaFour.Column.FaceConditions
noncomputable section
open Finset
variable {n A m l r : ℕ} {q : Tensor}

def lowerSum (g : Slice) (i j : ℕ) := ∑ k ∈ range i, bin i k * g k (i+j-k)

theorem one_step {g : Slice} (cap : ∀ i j, m+2 < j → g i j = 0) (i : ℕ) :
    lowerSum g (i+1) m / bin (i+1) i = g i (m+1) + lowerSum g i (m+1) / 6 := by
  rw [lowerSum,lowerSum,sum_range_succ,show i+1+m-i=m+1 by omega,add_div,
    mul_div_cancel_left₀ _ (adjacent_ne _),add_comm]
  congr 1
  rw [sum_div,sum_div]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  rcases eq_or_lt_of_le (show j+1 ≤ i by omega) with e|e
  · subst i
    rw [show j+1+1+m-j=m+2 by omega,show j+1+(m+1)-j=m+2 by omega]
    apply (div_eq_div_iff (adjacent_ne _) (by norm_num : (6:ℚ) ≠ 0)).mpr
    linear_combination g j (m+2) * adjacent_step j
  rw [cap j _ (by omega),cap j _ (by omega),mul_zero,mul_zero,zero_div,zero_div]

theorem two_lowerSum {f : Slice} (h : ∀ a b, two f a b = 0) (i j : ℕ) :
    lowerSum (fun a b => f a b - f b a) i j = f j i := by
  have e := h i j
  rw [two,jump] at e
  rw [show f j i = -∑ a ∈ range i, bin i a * (f (i+j-a) a - f a (i+j-a)) from
    eq_neg_of_add_eq_zero_left e,← sum_neg_distrib]
  apply sum_congr rfl
  intro a _
  ring

theorem rest_step {f : Slice} (h : ∀ a b, two f a b = 0)
    (hc : ∀ i j, m+1 < i → f i j = 0) (j : ℕ) :
    f m (j+1) / bin (j+1) j = f j (m+1) - 5/6*f (m+1) j := by
  have e := one_step (m:=m) (g:=fun a b => f a b - f b a)
    (fun a b t => by rw [two_cap h hc _ _ t,hc _ _ (by omega),sub_zero]) j
  rw [two_lowerSum h,two_lowerSum h] at e
  linear_combination e

variable (p : FaceConditions n A q)
include p

theorem part_lowerSum (a b c : ℕ) :
    lowerSum (fun x y => skew q A x y c) a b = part q A b a c := (p.part_moment b a c).symm

theorem skew_next (h : High q A (m+1)) (i k : ℕ) :
    skew q A i (m+1) k = part q A m (i+1) k / bin (i+1) i -
      part q A (m+1) i k / 6 := by
  have e := one_step (m:=m) (g:=fun x y => skew q A x y k)
    (fun a b t => p.skew_upper h a b k t) i
  rw [p.part_lowerSum,p.part_lowerSum] at e
  linear_combination -e

theorem second_step (h : High q A (m+1)) (i j : ℕ) :
    rest q A (m+1) i (j+1) / bin (j+1) j =
    q i j (m+2) (A+1) -
      (bin (m+2) (m+1)+5)/6 * (part q A (m+1) (i+1) j / bin (i+1) i) -
      5/6 * (part q A (m+1) (j+1) i / bin (j+1) j) +
      (bin (m+1) m-1) * part q A m (i+1) (j+1) / (bin (i+1) i*bin (j+1) j) := by
  have t := rest_step (m:=m+1) (p.rest_kernel i) (p.cut h i) j
  rw [p.rest_upper_edge h,show rest q A i j (m+2) = q i j (m+2) (A+1) - part q A i j (m+2) by rfl,
    p.part_sym i j (m+2),p.part_shift i (m+1) j] at t
  have e := rest_skew (q:=q) (A:=A) i (m+1) (j+1)
  rw [p.skew_next h,p.part_shift i m (j+1),p.part_sym (m+1) i (j+1)] at e
  have r := congrArg (fun x => x / bin (j+1) j) e
  simp only [sub_div,add_div] at r
  linear_combination t - r

#print axioms TasakaFour.Column.FaceConditions.one_step
#print axioms TasakaFour.Column.FaceConditions.second_step

end
end TasakaFour.Column.FaceConditions
