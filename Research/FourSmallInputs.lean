import FourSmallSlots
import FourSmallRows

/-! # Three strictly triangular sums giving the low-input evaluations

The eight terms left after the first insertion give four times a
single bracket. The remaining two sums only shift the two free slots.
-/
namespace TasakaFour.Column
noncomputable section
open Finset
variable {n l : ℕ} {q : Rows n}

private theorem eval_four (f : Tensor) (r j x y : ℕ) :
    (bracket f r j x y - bracket f r j y x) -
    (bracket f r x y j - bracket f r y x j) -
    (bracket f j x y r - bracket f j y x r) +
    (bracket f x y j r - bracket f y x j r) = 4 * bracket f x y j r := by
  unfold bracket frontComm backComm
  ring

def innerRow (q : Rows n) (d r j v : ℕ) :=
  shortRow d v (fun x y => bracket (values q) x y j r)

def middleRow (q : Rows n) (d a r u : ℕ) :=
  shortRow a u (innerRow q d r)

variable (h : MinSupport l (allBrackets n q))
include h

theorem small_inner (d r j v : ℕ) (hv : v<l) (e : d+r+j+v=n) :
    let U := zval (allBrackets n q)
    U d r j v - U d r v j - U d j v r + U d v j r = 4 * innerRow q d r j v := by
  dsimp only
  rw [h.z_last d r j v hv e,h.z_middle d r j v hv (by omega),
    h.z_middle d j r v hv (by omega),h.z_first d j r v hv (by omega)]
  unfold jump innerRow shortRow
  simp only [allBrackets_values,← sum_sub_distrib,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  linear_combination bin d i * eval_four (values q) r j (d+v-i) i

theorem small_middle (d a r u : ℕ) (ha : a<l) (hu : u<l) (e : d+a+r+u=n) :
    let V := yval (allBrackets n q)
    V d a r u - V d a u r = 4 * middleRow q d a r u := by
  dsimp only
  rw [h.y_last d a r u ha hu e,h.y_middle d a r u ha hu (by omega)]
  unfold jump middleRow shortRow
  simp only [← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  linear_combination bin a i * small_inner h d r (a+u-i) i (by omega) (by omega)

theorem small_outer (hq : Vanishes (Z n) q) (d a b c : ℕ)
    (ha : a<l) (hb : b<l) (hc : c<l) (e : d+a+b+c=n) :
    shortRow b c (middleRow q d a) = 0 := by
  have w := small_brown hq h ha hb hc d
  simp only [brownColumn,LinearMap.comp_apply] at w
  rw [move_X _ _ _ _ _ e] at w
  let V := yval (allBrackets n q)
  change V d a c b + jump b c (fun i j => V d a i j) = 0 at w
  have z : V d a c b = 0 := h.y_two d a c b ha hc hb (by omega)
  rw [z,zero_add] at w
  suffices 4 * shortRow b c (middleRow q d a) = 0 by
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  refine Eq.trans ?_ w
  unfold shortRow jump
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  dsimp only [V]
  rw [small_middle h d a (b+c-i) i ha (by omega) (by omega)]
  ring

#print axioms TasakaFour.Column.small_outer
end
end TasakaFour.Column
