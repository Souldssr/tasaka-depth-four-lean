import FourOuter
import FourSeparation

/-! # Factorial duality for a pair

Taking the difference and dividing by the two factorials sends a
right null vector to a row period. The identity follows from a
transpose relation for the binomial kernel.
-/
namespace TasakaFour.Column
noncomputable section
open Finset BrownThree Moments

theorem bin_transpose (u v i j : ℕ) (h : u+v=i+j) :
    bin u j * (scale i * scale j) = bin i v * (scale u * scale v) := by
  unfold bin scale
  by_cases e : j ≤ u
  · rw [Nat.cast_choose ℚ (show 2*(j+1) ≤ 2*(u+1) by omega),
      Nat.cast_choose ℚ (show 2*(v+1) ≤ 2*(i+1) by omega),
      show 2*(i+1)-2*(v+1)=2*(u+1)-2*(j+1) by omega]
    have pos (a : ℕ) : (a.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos a).ne'
    field_simp
  · rw [Nat.choose_eq_zero_of_lt (show 2*(u+1) < 2*(j+1) by omega),
      Nat.choose_eq_zero_of_lt (show 2*(i+1) < 2*(v+1) by omega)]
    simp

theorem beta_transpose (u v i j : ℕ) (h : u+v=i+j) :
    beta u i j / (scale u * scale v) =
      (bin i v - bin j v) / (scale i * scale j) := by
  change (bin u j - bin u i) / _ = _
  apply (div_eq_div_iff (mul_ne_zero (scale_ne u) (scale_ne v))
    (mul_ne_zero (scale_ne i) (scale_ne j))).mpr
  rw [sub_mul,sub_mul,bin_transpose u v i j h,mul_comm (scale i),bin_transpose u v j i (by omega)]

def reflectPair (f : Slice) (u v : ℕ) : ℚ :=
  (f u v - f v u) / (scale u * scale v)

theorem reflect_sum (f : Slice) (i j S : ℕ) (h : i+j=S) :
    (∑ u ∈ range (S+1), reflectPair f u (S-u) * beta u i j) =
      (pair i S f - pair j S f) / (scale i * scale j) := by
  let g (u : ℕ) := (bin i (S-u) - bin j (S-u)) * f (S-u) u
  have r : ∑ u ∈ range (S+1), g (S-u) = ∑ u ∈ range (S+1), g u := by
    simpa using sum_range_reflect g (S+1)
  have e : (∑ u ∈ range (S+1), reflectPair f u (S-u) * beta u i j) =
      ((∑ u ∈ range (S+1), (bin i (S-u)-bin j (S-u))*f u (S-u)) -
        (∑ u ∈ range (S+1), g u)) / (scale i * scale j) := by
    rw [← sum_sub_distrib,Finset.sum_div]
    apply sum_congr rfl
    intro u hu
    have := mem_range.mp hu
    rw [reflectPair,div_mul_eq_mul_div,mul_div_assoc, beta_transpose u (S-u) i j (by omega)]
    unfold g
    ring
  rw [e,← r,pair,pair,← sum_sub_distrib,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro u hu
  have := mem_range.mp hu
  unfold g
  rw [show S-(S-u)=u by omega]
  unfold beta bin
  ring

theorem reflect_apply (S : ℕ) (f : Slice) (i : Head S) :
    (pairRows S).vecMulLinear (fun u => reflectPair f u.val (S-u.val)) i =
      (two f i.val (S-i.val) - two f (S-i.val) i.val) / (scale i.val * scale (S-i.val)) := by
  change (∑ u, reflectPair f u.val (S-u.val) * pairRows S u i) = _
  simp only [pairRows,Matrix.of_apply,mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,
    sum_ite_eq',mem_univ,ite_true]
  have e : (∑ u : Head S, reflectPair f u.val (S-u.val) * beta u.val i.val (S-i.val)) =
      (pair i.val S f - pair (S-i.val) S f) / (scale i.val * scale (S-i.val)) := by
    rw [← reflect_sum f _ _ S (by omega)]
    exact Fin.sum_univ_eq_sum_range (fun u => reflectPair f u (S-u) * beta u i.val (S-i.val)) (S+1)
  rw [e,two_eq,two_eq,show i.val+(S-i.val)=S by omega,show S-i.val+i.val=S by omega,reflectPair]
  ring

theorem reflect_period (S : ℕ) (f : Slice) (h : ∀ a b, a+b=S → two f a b = 0) :
    (pairRows S).vecMulLinear (fun u => reflectPair f u.val (S-u.val)) = 0 := by
  funext i
  rw [reflect_apply,h _ _ (by omega),h _ _ (by omega),sub_self,zero_div]
  rfl

#print axioms TasakaFour.Column.reflect_period
end
end TasakaFour.Column
