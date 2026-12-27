import FourPanelPeriod

/-! # Binomial coefficients of the weighted difference -/
namespace TasakaFour.Column.Period
noncomputable section
open Finset Moments

private theorem sum_pairs (a : ℕ → ℚ) (m : ℕ) :
    ∑ k ∈ range (2*m+1), a k =
      ∑ j ∈ range (m+1), a (2*j) + ∑ j ∈ range m, a (2*j+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)+1 = 2*m+1+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      sum_range_succ (fun j => a (2*j)) (m+1),sum_range_succ (fun j => a (2*j+1)) m]
    rw [show 2*(m+1) = 2*m+1+1 by omega]
    ring_nf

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

private theorem shift_term (n l : ℕ) (hl : l ≤ n) (x y : ℚ) :
    (((x+y)^(2*(n-l+1)) + (x-y)^(2*(n-l+1)))/2 - x^(2*(n-l+1))) *
      y^(2*l) =
    y^(2*(n+1)) + ∑ i ∈ range n, if i < n-l then
      bin (n-l) i * (x^(2*(i+1))*y^(2*(n-i))) else 0 := by
  rw [shift_expansion,sum_range_succ]
  simp only [Nat.sub_self,pow_zero,mul_one,Nat.choose_self,Nat.cast_one,
    add_sub_cancel_right]
  rw [sum_range_succ',add_mul,sum_mul]
  simp only [Nat.mul_zero,pow_zero,one_mul,tsub_zero,Nat.choose_zero_right,Nat.cast_one,
    mul_one,← pow_add,show 2*(n-l+1)+2*l=2*(n+1) by omega,add_comm _ (y^(2*(n+1)))]
  congr 1
  rw [← sum_filter]
  have filt : (range n).filter (fun i => i < n-l) = range (n-l) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [filt]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  unfold bin
  rw [show 2*(n-i)=2*(n-l+1)-2*(i+1)+2*l by omega,pow_add y]
  ring

def coeff (n : ℕ) (g : Slice) (i : ℕ) : ℚ :=
  ∑ l ∈ range (n-i), reflectPair g (n-l) l * bin (n-l) i

theorem expand (n : ℕ) (g : Slice) (x y : ℚ) :
    shift n g x y =
      ∑ i ∈ range n, coeff n g i * (x^(2*(i+1))*y^(2*(n-i))) := by
  have z : (∑ l ∈ range (n+1), reflectPair g (n-l) l) = 0 := by
    have e := skew n g 1 1
    simp only [form,one_pow,mul_one] at e
    linarith
  let M (i : ℕ) := x^(2*(i+1)) * y^(2*(n-i))
  let a (l : ℕ) := reflectPair g (n-l) l
  calc
    _ = ∑ l ∈ range (n+1), a l * (y^(2*(n+1)) +
          ∑ i ∈ range n, if i < n-l then bin (n-l) i * M i else 0) := by
      simp only [shift,form,mul_sum,←sum_add_distrib,sum_div,←sum_sub_distrib]
      apply sum_congr rfl
      intro l hl
      have p := shift_term n l (Nat.le_of_lt_succ (mem_range.mp hl)) x y
      dsimp only [M,a]
      rw [← p,show 2*(n-l+1)=2*(n-l)+2 by omega]
      simp only [pow_add]
      ring
    _ = ∑ i ∈ range n, coeff n g i * M i := by
      simp only [mul_add,mul_sum,mul_ite,mul_zero,sum_add_distrib]
      rw [← sum_mul,show (∑ l ∈ range (n+1), a l)=0 from z,zero_mul,zero_add,sum_comm]
      apply sum_congr rfl
      intro i _
      have filt : (range (n+1)).filter (fun l => i < n-l) = range (n-i) := by
        ext l
        simp only [mem_filter,mem_range]
        omega
      rw [← sum_filter,filt,coeff,sum_mul]
      apply sum_congr rfl
      intro l _
      exact (mul_assoc _ _ _).symm

theorem shift_of_pal {n : ℕ} {g : Slice}
    (h : ∀ i j, i+j=n → coeff (n+1) g i = coeff (n+1) g j) :
    ∀ x y, shift (n+1) g x y = shift (n+1) g y x := by
  intro x y
  rw [expand,expand,← sum_range_reflect _ (n+1)]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show n+1-1-i=n-i by omega,h (n-i) i (by omega),
    show n+1-(n-i)=i+1 by omega,show n+1-i=n-i+1 by omega,mul_comm (x^_)]

#print axioms TasakaFour.Column.Period.expand
end
end TasakaFour.Column.Period
