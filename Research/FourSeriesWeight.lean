import FourTriGradient

/-!
# Even divided powers for a family of period polynomials

The convolution of two positive even exponentials is the even
part of their sum after removing the two pure powers.
-/
namespace TasakaFour.Column.Series
noncomputable section
open Finset BrownThree Moments
open TasakaFour.SliceForm (Binary Hom Parity ZeroTrace slide)
variable {s n r k : ℕ} {p : Binary}

def atom (i : ℕ) (x : ℚ) := x^(2*i) / scale i

def weight (r : ℕ) : Binary := fun x y =>
  ∑ i ∈ range (r+1), atom i x * atom (r-i) y

theorem atom_zero (x : ℚ) : atom 0 x = 1/2 := by
  norm_num [atom,scale,Nat.factorial]

theorem weight_zero (x y : ℚ) : weight 0 x y = 1/4 := by
  simp [weight,atom_zero]
  norm_num

theorem weight_symm (r : ℕ) (x y : ℚ) : weight r x y = weight r y x := by
  unfold weight
  rw [← sum_range_reflect _ (r+1)]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show r+1-1-i=r-i by omega,show r-(r-i)=i by omega,mul_comm]

theorem weight_even (r : ℕ) (x y : ℚ) : weight r (-x) y = weight r x y := by
  simp only [weight,atom,pow_mul (-x) 2,neg_sq,pow_mul x 2]

theorem weight_hom (r : ℕ) : Hom (2*r) (weight r) := by
  apply H.sum _ (fun i x y _ => atom i x * atom (r-i) y)
  intro i hi
  have := mem_range.mp hi
  have a := H.atom (2*i) (2*(r-i)) 0 (1 / (scale i * scale (r-i)))
    (show 2*i + 2*(r-i)+0=2*r by omega)
  convert a using 1
  funext x y z
  unfold atom
  ring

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

theorem split_weight (r : ℕ) (x y : ℚ) :
    ((x+y)^(2*(r+2))+(x-y)^(2*(r+2)))/2 / scale (r+1) =
      x^(2*(r+2)) / scale (r+1) + y^(2*(r+2)) / scale (r+1) +
      x^2*y^2*weight r x y := by
  rw [shift_expansion (r+1),sum_range_succ,sum_range_succ']
  simp only [Nat.sub_self,pow_zero,mul_one,Nat.choose_self,Nat.cast_one,
    Nat.mul_zero,one_mul,tsub_zero,Nat.choose_zero_right]
  rw [add_div,add_div,sum_div,weight,mul_sum]
  have b : ∀ i ∈ range (r+1),
      x^(2*(i+1))*y^(2*(r+1+1)-2*(i+1)) *
        (Nat.choose (2*(r+1+1)) (2*(i+1)) : ℚ) / scale (r+1) =
      x^2*y^2*(atom i x * atom (r-i) y) := by
    intro i hi
    have := mem_range.mp hi
    rw [Nat.cast_choose ℚ (show 2*(i+1) ≤ 2*(r+1+1) by omega),
      show 2*(r+1+1)-2*(i+1) = 2*(r-i+1) by omega]
    have h (n : ℕ) : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    unfold atom scale
    rw [show 2*(i+1)=2*i+2 by omega,show 2*(r-i+1)=2*(r-i)+2 by omega,pow_add,pow_add]
    field_simp
  rw [sum_congr rfl b]
  ring

#print axioms TasakaFour.Column.Series.split_weight
end
end TasakaFour.Column.Series
