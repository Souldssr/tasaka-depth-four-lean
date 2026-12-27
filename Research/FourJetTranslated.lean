import FourJetSolution

/-! # Evaluating the nonconstant term on a reflected diagonal -/
namespace TasakaFour.Column.Jet
noncomputable section
open Finset Curvature FaceConditions
variable {s n m r : ℕ} {f g : Slice} {a b c d : ℚ}
variable {u v : ℕ → ℚ}

def extra (k : ℕ) : ℚ := ∑ t ∈ range k, bin k t * 4^(t+1)

private theorem shift_expansion (i : ℕ) (x y : ℚ) :
    ((x+y)^(2*(i+1))+(x-y)^(2*(i+1)))/2 =
      ∑ j ∈ range (i+1+1),
        x^(2*j) * y^(2*(i+1)-2*j) * (Nat.choose (2*(i+1)) (2*j) : ℚ) := by
  have e (x : ℚ) : (x+y)^(2*(i+1)) =
      ∑ j ∈ range (i+1+1),
        x^(2*j) * y^(2*(i+1)-2*j) * (Nat.choose (2*(i+1)) (2*j) : ℚ)
      + ∑ j ∈ range (i+1),
        x^(2*j+1) * y^(2*(i+1)-(2*j+1)) * (Nat.choose (2*(i+1)) (2*j+1) : ℚ) := by
    rw [add_pow,sum_pairs]
  have neg (t : ℚ) : (-t)^(2*(i+1))=t^(2*(i+1)) := by rw [pow_mul,neg_sq,← pow_mul]
  rw [show x-y = -(-x+y) by ring,neg,e x,e (-x)]
  simp only [pow_succ (-x) (2*_),pow_mul (-x) 2,neg_sq,mul_neg,neg_mul,
    Finset.sum_neg_distrib]
  ring_nf

theorem extra_eq (k : ℕ) : 2*extra k = 9^(k+1)-1-2*4^(k+1) := by
  have t := shift_expansion k 2 1
  rw [sum_range_succ,sum_range_succ'] at t
  norm_num only [show (2:ℚ)+1=3 by norm_num,show (2:ℚ)-1=1 by norm_num,
    one_pow,mul_one,pow_mul (3:ℚ) 2,pow_mul (2:ℚ) 2,show (3:ℚ)^2=9 by norm_num,
    show (2:ℚ)^2=4 by norm_num,Nat.choose_self,Nat.choose_zero_right,Nat.cast_one,pow_zero] at t
  unfold extra bin
  simp only [mul_comm (4^(_ : ℕ) : ℚ)] at t
  linear_combination -2*t

def portion (u : ℕ → ℚ) (k i : ℕ) := ∑ r ∈ range k, bin k r * u (i+(r+1))

theorem translated_eq (u : ℕ → ℚ) (k i j : ℕ) :
    translated u k i j = (u i-u j) + (portion u k i - portion u k j) := by
  rw [translated,sum_range_succ',portion,portion,← sum_sub_distrib,add_comm]
  simp only [Nat.mul_zero,Nat.choose_zero_right,Nat.cast_one,add_zero,one_mul,
    bin,mul_sub]

theorem Reflection.portions (p : Reflection s u c) (i j k : ℕ) (e : i+j+k=s) :
    portion u k i - portion u k j = c*(4^i-4^j)*extra k := by
  rw [portion,portion]
  conv_lhs => rhs; rw [← sum_range_reflect _ k]
  rw [← sum_sub_distrib,extra,mul_sum]
  have v : (∑ r ∈ range k, bin k r * 4^(k-1-r+1)) = extra k := by
    conv_lhs => rw [← sum_range_reflect _ k]
    apply sum_congr rfl
    intro r hr
    have := mem_range.mp hr
    rw [bin_rev _ _ this,show k-1-(k-1-r)=r by omega]
  have w : c*(4:ℚ)^j * extra k =
      ∑ r ∈ range k, c*(4:ℚ)^j * (bin k r * 4^(k-1-r+1)) := by
    rw [← mul_sum,v]
  have t : c*(4:ℚ)^j * extra k = ∑ r ∈ range k, c*(4:ℚ)^j * (bin k r * 4^(r+1)) :=
    mul_sum _ _ _
  have y := congrArg (fun z => (∑ r ∈ range k, c*(4:ℚ)^i*(bin k r * 4^(r+1))) - z)
    (w.symm.trans t)
  rw [← sum_sub_distrib,← sum_sub_distrib] at y
  refine Eq.trans ?_ (Eq.trans y ?_)
  · apply sum_congr rfl
    intro r hr
    have := mem_range.mp hr
    rw [bin_rev _ _ this,← mul_sub,p _ _ (by omega) (by omega) (by omega),
      pow_add 4 i,pow_add 4 j]
    ring
  apply sum_congr rfl
  intro r _
  ring

theorem Reflection.formula (p : Reflection s u c) (i j k : ℕ) (e : i+j+k=s) :
    translated u k i j = (u i-u j) + c*(4^i-4^j)*extra k := by
  rw [translated_eq,p.portions _ _ _ e]

#print axioms TasakaFour.Column.Jet.extra_eq
#print axioms TasakaFour.Column.Jet.Reflection.formula
end
end TasakaFour.Column.Jet
