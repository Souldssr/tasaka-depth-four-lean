import FourSeriesRise

/-! # A single period supplies a solution in every lower degree -/
namespace TasakaFour.Column.Series
noncomputable section
open Finset BrownThree Moments
open TasakaFour.SliceForm (Binary Hom Parity ZeroTrace slide trace3)
variable {s n r k : ℕ} {p : Binary}

theorem mark_parity (h : Parity p) (r : ℕ) : Parity (mark r p) := by
  constructor
  · intro x y
    rw [mark,mark,weight_even,h.even]
  intro x y
  rw [mark,mark,weight_symm,h.skew x y]
  ring

theorem mark_hom (h : Hom n p) (r : ℕ) : Hom (2*r+n) (mark r p) :=
  (weight_hom r).mul h

theorem mark_zero (p : Binary) (x y : ℚ) : mark 0 p x y = p x y/4 := by
  rw [mark,weight_zero]
  ring

theorem rise_zero (p : Binary) (x y : ℚ) :
    2*rise 0 p x y =
    ((x+y)^2*p x (x+y) + (x-y)^2*p x (x-y))/2 - y^2*p x y := by
  norm_num [rise,scale,Nat.factorial]
  ring

theorem rise_mark (p : Binary) (r : ℕ) (x y : ℚ) :
    2*rise 0 (mark r p) x y =
      ∑ i ∈ range (r+1), atom i x * rise (r-i) p x y := by
  rw [rise_zero]
  simp only [mark,weight,sum_mul,mul_sum,← sum_add_distrib,sum_div,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [rise,show 2*(r-i+1)=2*(r-i)+2 by omega,pow_add,pow_add,pow_add]
  simp only [atom]
  ring

theorem first_flat (p : Binary) (h : Parity p) (v : ZeroTrace p) (x y : ℚ) :
    rise 0 p x y = rise 0 p y x := by
  apply sub_eq_zero.mp
  rw [rise_difference h,show trace3 p x y=0 from v x y,
    show trace3 p x (-y)=0 from v x (-y)]
  ring

theorem rise_sub (p q : Binary) (r : ℕ) (x y : ℚ) :
    rise r (fun a b => p a b - q a b) x y = rise r p x y - rise r q x y := by
  unfold rise
  ring

theorem rise_scale (p : Binary) (c : ℚ) (r : ℕ) (x y : ℚ) :
    rise r (fun a b => c * p a b) x y = c * rise r p x y := by
  unfold rise
  ring

#print axioms TasakaFour.Column.Series.rise_mark
end
end TasakaFour.Column.Series
