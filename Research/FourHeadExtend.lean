import FourHeadSplit

/-!
# Extending the slice at index one by a symmetric binomial sum

The kernel of restriction to index one is supported on i,j ≥ 1 and
k ≥ 2. On that kernel there are as many skew entries as nontrivial
commutation equations.
-/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions
variable {P : Triple.Form} {g : Slice}

/-- Extend g using the coefficients of the reduced even coproduct. -/
def extend (g : Slice) : Triple.Form := fun i j k =>
  ∑ r ∈ range k, bin k r * g (i+r) (j+(k-1-r))

theorem bin_rev (k r : ℕ) (hr : r < k) : bin k (k-1-r) = bin k r := by
  unfold bin
  rw [show 2*(k-1-r+1)=2*(k+1)-2*(r+1) by omega,Nat.choose_symm (by omega)]

theorem extend_split (e : ∀ i j, g i j = -g j i) : Split (extend g) := by
  constructor
  · intro i j k
    rw [extend,extend,← sum_neg_distrib,← sum_range_reflect _ k]
    apply sum_congr rfl
    intro r hr
    have h := mem_range.mp hr
    rw [bin_rev _ _ h,show k-1-(k-1-r)=r by omega,e (i+(k-1-r)),mul_neg]
  · intro a x b
    simp only [lowerSum,extend,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    have := mem_range.mp hj
    rw [add_comm i j,show a+x-i+(b-1-j)=b+x-j+(a-1-i) by omega]
    ring

theorem extend_one (g : Slice) (i j : ℕ) : extend g i j 1 = 6 * g i j := by
  simp only [extend,sum_range_one,add_zero,tsub_self]
  norm_num [bin,Nat.choose]

def seed (P : Triple.Form) : Slice := fun i j => P i j 1 / 6

def rest (P : Triple.Form) : Triple.Form := fun i j k => P i j k - extend (seed P) i j k

theorem rest_one (P : Triple.Form) (i j : ℕ) : rest P i j 1 = 0 := by
  rw [rest,extend_one,seed]
  ring

namespace Split
variable (p : Split P)
include p

theorem rest_split : Split (rest P) := by
  have e := extend_split (g:=seed P) fun i j => by rw [seed,seed,p.skew i j]; ring
  constructor
  · intro i j k
    rw [rest,rest,p.skew i j,e.skew i j]
    ring
  intro a x b
  simp only [rest,lowerSum,mul_sub,sum_sub_distrib]
  exact congrArg₂ (· - ·) (p.commute a x b) (e.commute a x b)

theorem at_zero (i j : ℕ) : P i j 0 = 0 := by
  have v (a x : ℕ) : lowerSum (fun i j => P i j 0) a x = 0 := by
    rw [p.commute]
    simp [lowerSum]
  have e := jump_detect (halves (fun x y => P x y 0)) (i+j)
    (fun a b _ => by rw [halves_jump (f:=fun x y => P x y 0)
      (fun x y => p.skew x y 0),v,neg_zero]) i j rfl
  exact (halves_eq (f:=fun x y => P x y 0) (fun x y => p.skew x y 0) i j).symm.trans
    (sub_eq_zero.mpr e)

theorem rest_first (j k : ℕ) : rest P 0 j k = 0 := by
  cases j with
  | zero => exact neg_eq_self.mp (p.rest_split.skew _ _ _).symm
  | succ j =>
    have e := p.rest_split.commute 1 j k
    simp only [lowerSum,sum_range_one,rest_one,mul_zero,sum_const_zero,tsub_zero] at e
    rw [add_comm 1] at e
    exact (mul_eq_zero.mp e).resolve_left (adjacent_ne 0)

theorem rest_support {i j k : ℕ} (h : rest P i j k ≠ 0) : 1 ≤ i ∧ 1 ≤ j ∧ 2 ≤ k := by
  have a : i ≠ 0 := fun z => h (by rw [z,p.rest_first])
  have b : j ≠ 0 := fun z => h (by rw [z,p.rest_split.skew,p.rest_first,neg_zero])
  have c : k ≠ 0 := fun z => h (by rw [z,p.rest_split.at_zero])
  have d : k ≠ 1 := fun z => h (by rw [z,rest_one])
  omega

end Split

#print axioms TasakaFour.Column.Curvature.extend_split
#print axioms TasakaFour.Column.Curvature.extend_one
#print axioms TasakaFour.Column.Curvature.Split.rest_support

end
end TasakaFour.Column.Curvature
