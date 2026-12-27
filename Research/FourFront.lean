import FourColumnEq

/-! # The right equation at and beyond the largest first index -/
namespace TasakaFour.Column
noncomputable section
open Finset BrownThree

def bin (a i : ℕ) : ℚ := (2*(a+1)).choose (2*(i+1))

/-- The form with truncated binomial sums explicitly separates terms
whose first or second index is strictly higher than the input k. -/
theorem advance (a k : ℕ) (g : Slice) :
    g a k + pair a (a+k) g = g k a +
      ∑ i ∈ range a, bin a i * (g (a+k-i) i - g i (a+k-i)) := by
  let f (i : ℕ) := bin a (a+k-i) * g i (a+k-i)
  have rev : ∑ i ∈ range (a+k+1), f i =
      ∑ i ∈ range (a+k+1), bin a i * g (a+k-i) i := by
    have hr : ∑ i ∈ range (a+k+1), f (a+k-i) = ∑ i ∈ range (a+k+1), f i := by
      simpa using sum_range_reflect f (a+k+1)
    rw [← hr]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    unfold f
    rw [show a+k-(a+k-i)=i by omega]
  let p (i : ℕ) := bin a i * (g (a+k-i) i - g i (a+k-i))
  have e : pair a (a+k) g = ∑ i ∈ range (a+1), p i := by
    calc
      _ = (∑ i ∈ range (a+k+1), f i) -
          ∑ i ∈ range (a+k+1), bin a i * g i (a+k-i) := by
        simp only [pair,BrownThree.beta,sub_mul,sum_sub_distrib,f,bin]
      _ = ∑ i ∈ range (a+k+1), p i := by
        rw [rev,← sum_sub_distrib]
        simp only [p,mul_sub]
      _ = _ := by
        symm
        apply sum_subset (range_mono (by omega))
        intro i _ hi
        have := mt mem_range.mpr hi
        unfold p bin
        rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]
  have ep : p a = g k a - g a k := by simp [p,bin]
  rw [e,sum_range_succ,ep]
  unfold p
  ring

variable {q : Tensor} {n A : ℕ}

def lower (q : Tensor) (k a c d : ℕ) :=
  q k a c d + pair a (a+c) (fun i j => q k i j d) + pair a (a+d) (fun i j => q k c i j)

theorem at_level (he : Equation n q) (k a c d : ℕ) (ht : k+a+c+d=n) :
    lower q k a c d = ∑ i ∈ range a, bin a i * (q i (a+k-i) c d - q (a+k-i) i c d) := by
  have h := he a k c d (by omega)
  rw [advance a k (fun i j => q i j c d)] at h
  unfold lower
  have e : ∑ i ∈ range a, bin a i * (q i (a+k-i) c d - q (a+k-i) i c d) =
      -(∑ i ∈ range a, bin a i * (q (a+k-i) i c d - q i (a+k-i) c d)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro _ _
    ring
  rw [e]
  linear_combination h

/-- A nonzero second entry can exceed the first support bound by at most one. -/
theorem second_cap (he : Equation n q)
    (ha : ∀ a b c d, q a b c d ≠ 0 → a ≤ A) :
    ∀ i j c d, i+j+c+d=n → A+1 < j → q i j c d = 0 := by
  have z (a b c d) (hx : A < a) : q a b c d = 0 := by
    by_contra ne
    exact hx.not_ge (ha _ _ _ _ ne)
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro j c d ht hj
    let k := j-1
    have hk : A < k := by unfold k; omega
    have h := at_level he k (i+1) c d (by unfold k; omega)
    have l : lower q k (i+1) c d = 0 := by simp [lower,pair,fun b c d => z k b c d hk]
    have s : (∑ x ∈ range i, bin (i+1) x *
        (q x (i+1+k-x) c d - q (i+1+k-x) x c d)) = 0 := by
      apply sum_eq_zero
      intro x hx
      have := mem_range.mp hx
      rw [ih x this _ c d (by omega) (by omega),z _ _ _ _ (by omega),sub_zero,mul_zero]
    rw [l,sum_range_succ,s,zero_add,show i+1+k-i=j by omega,z j i c d (by omega),sub_zero] at h
    have hp : 0 < bin (i+1) i := by
      unfold bin
      exact_mod_cast Nat.choose_pos (by omega)
    exact (mul_eq_zero.mp h.symm).resolve_left hp.ne'

theorem front_boundary (he : Equation n q)
    (ha : ∀ a b c d, q a b c d ≠ 0 → a ≤ A)
    (a c d : ℕ) (ht : A+(a+1)+c+d=n) :
    lower q A (a+1) c d = bin (a+1) a * q a (A+1) c d := by
  have z (x i : ℕ) (hx : A < x) : q x i c d = 0 := by
    by_contra ne
    exact hx.not_ge (ha _ _ _ _ ne)
  rw [at_level he A _ _ _ ht,sum_range_succ,show a+1+A-a=A+1 by omega,
    z (A+1) a (by omega),sub_zero]
  apply add_eq_right.mpr
  apply sum_eq_zero
  intro i hi
  have := mem_range.mp hi
  rw [second_cap he ha i _ _ _ (by omega) (by omega),z _ _ (by omega),sub_zero,mul_zero]

#print axioms TasakaFour.Column.second_cap
#print axioms TasakaFour.Column.front_boundary
end
end TasakaFour.Column
