import BrownEquations
import BrownContract

/- A fixed tensor for the cyclic shift satisfies the period step in every
   pair. The estimate on the unit polydisk excludes a nonzero tensor. -/
namespace BrownThree
noncomputable section
variable {n : ℕ}

theorem fixed_step {p : vp n} (h : bracket n p = 0) : PeriodStep (encode n p.val) := by
  intro x y z
  have a : encode n p.val (-y) (x-y) z = -encode n p.val (x-y) y z := by
    simpa only [encode,combine_eval,mon,powE_neg] using fixed_swap h (x-y) y z
  have b : encode n p.val (y-x) (-x) z = -encode n p.val x (x-y) z := by
    rw [show y-x= -(x-y) by ring]
    simpa only [encode,combine_eval,mon,powE_neg] using fixed_swap h x (x-y) z
  have t := fixed_norm h x y z
  rw [a,b] at t
  linear_combination t

theorem fixed_zero {p : vp n} (h : bracket n p = 0) : p = 0 := by
  apply Subtype.ext
  exact periodic_tensor_zero p.val (fixed_cyclic h) (fixed_step h)

theorem bracket_injective (n : ℕ) : Function.Injective (bracket n) := by
  intro p q h
  exact sub_eq_zero.mp (fixed_zero (p := p-q) (by rw [map_sub,h,sub_self]))

end
end BrownThree
