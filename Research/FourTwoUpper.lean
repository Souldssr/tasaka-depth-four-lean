import FourFaceChain

/-!
# Upper end of a binary right null vector

A cut at m on the first index is equivalent to a cut at m+1 on the
second. On the boundary the two coefficients differ by a binomial factor.
The reflection with this factor on both sides has trivial kernel.
-/
namespace TasakaFour.Column
noncomputable section
open Finset
open FaceConditions
variable {n A m L : ℕ} {q : Tensor} {f : Slice}

theorem two_cap (eq : ∀ i j, two f i j = 0) (h : ∀ i j, m < i → f i j = 0) :
    ∀ i j, m+1 < j → f i j = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro j hi
    have e := eq (i+1) (j-1)
    rw [two,h _ _ (by omega),jump,sum_range_succ] at e
    have z : (∑ x ∈ range i, bin (i+1) x *
        (f (i+1+(j-1)-x) x - f x (i+1+(j-1)-x))) = 0 := by
      apply sum_eq_zero
      intro x hx
      have := mem_range.mp hx
      rw [h _ _ (by omega),ih x this _ (by omega),sub_zero,mul_zero]
    rw [z,zero_add,zero_add,show i+1+(j-1)-i=j by omega,h j _ (by omega),zero_sub] at e
    exact neg_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (adjacent_ne _))

theorem two_boundary (eq : ∀ i j, two f i j = 0) (h : ∀ i j, m < i → f i j = 0)
    (j : ℕ) : f m (j+1) = bin (j+1) j * f j (m+1) := by
  have e := eq (j+1) m
  rw [two,jump,sum_range_succ] at e
  have z : (∑ x ∈ range j, bin (j+1) x *
      (f (j+1+m-x) x - f x (j+1+m-x))) = 0 := by
    apply sum_eq_zero
    intro x hx
    have := mem_range.mp hx
    rw [h _ _ (by omega),two_cap eq h _ _ (by omega),sub_zero,mul_zero]
  rw [z,zero_add,show j+1+m-j=m+1 by omega,h (m+1) j (by omega)] at e
  linear_combination e

theorem two_cap_iff (eq : ∀ i j, two f i j = 0) :
    (∀ i j, m < i → f i j = 0) ↔ (∀ i j, m+1 < j → f i j = 0) := by
  refine ⟨two_cap eq,?_⟩
  intro h i j hj
  induction j using Nat.strong_induction_on generalizing i with
  | h j ih =>
    have e := eq j i
    have z : jump j i f = 0 := by
      apply jump_low
      intro k hk
      rw [ih k hk _ (by omega),h _ _ (by omega)]
    rwa [two,z,add_zero] at e

theorem two_scaled_zero (eq : ∀ i j, two f i j = 0)
    (h : ∀ i j, f i (j+1) / bin (j+1) j = f j (i+1) / bin (i+1) i) :
    ∀ i j, f i j = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro j
    cases j with
    | zero => exact two_second_low eq (l:=0) (by intro _ _ h; omega) 0 i le_rfl
    | succ j =>
      have t := h i j
      rw [two_lead eq (l:=i) (fun k a hk => ih k hk a) j,
        mul_div_cancel_left₀ _ (adjacent_ne _)] at t
      have e := (div_eq_iff (adjacent_ne j)).mp t
      have p : bin (j+1) j - 1 ≠ 0 := (sub_pos.mpr (bin_next_gt j)).ne'
      exact (mul_eq_zero.mp
        (show (bin (j+1) j - 1)*f i (j+1)=0 by linear_combination -e)).resolve_left p

theorem adjacent_step (i : ℕ) :
    6 * bin (i+2) i = bin (i+2) (i+1) * bin (i+1) i := by
  have e := @Nat.choose_mul (2*(i+2+1)) (2*(i+1+1)) (2*(i+1)) (by omega)
  unfold bin
  rw [show (6:ℚ) = (Nat.choose 4 2 : ℚ) by norm_num [Nat.choose]]
  rw [show 2*(i+2+1)-2*(i+1)=4 by omega,
    show 2*(i+1+1)-2*(i+1)=2 by omega] at e
  rw [mul_comm]
  exact_mod_cast e.symm

#print axioms TasakaFour.Column.two_scaled_zero
#print axioms TasakaFour.Column.two_cap_iff

end
end TasakaFour.Column
