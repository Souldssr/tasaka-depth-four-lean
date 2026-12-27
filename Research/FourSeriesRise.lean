import FourSeriesWeight

/-!
# The weighted two-variable difference

Its antisymmetric part is the degreewise convolution of the two
positive even powers on every period polynomial. Conversely, its
lowest component detects the entire three-term relation.
-/
namespace TasakaFour.Column.Series
noncomputable section
open Finset BrownThree Moments
open TasakaFour.SliceForm (Binary Hom Parity ZeroTrace slide)
variable {s n r k : ℕ} {p : Binary}
open TasakaFour.SliceForm (trace3 third_hom)

def rise (r : ℕ) (p : Binary) : Binary := fun x y =>
  (((x+y)^(2*(r+1))*p x (x+y) + (x-y)^(2*(r+1))*p x (x-y))/2 -
      y^(2*(r+1))*p x y) / scale r

def mark (r : ℕ) (p : Binary) : Binary := fun x y => weight r x y * p x y

theorem rise_difference (h : Parity p) (r : ℕ) (x y : ℚ) :
    rise r p x y - rise r p y x =
      (((x+y)^(2*(r+1))*(p x y - trace3 p x y) +
        (x-y)^(2*(r+1))*(p x y - trace3 p x (-y)))/2 -
       (x^(2*(r+1))+y^(2*(r+1)))*p x y) / scale r := by
  have t : (y-x)^(2*(r+1))=(x-y)^(2*(r+1)) := by
    rw [show y-x= -(x-y) by ring,pow_mul,neg_sq,← pow_mul]
  rw [rise,rise,t,add_comm y x,show p y (y-x) = p y (x-y) by
    rw [show y-x= -(x-y) by ring,h.ev]]
  simp only [trace3,show -x-y= -(x+y) by ring,show -x- -y= -(x-y) by ring,
    h.ev,h.even,h.skew (x+y) x,h.skew (x-y) x,h.skew y x]
  ring

theorem first_period (h : Parity p) (hp : Hom n p)
    (v : ∀ x y, rise 0 p x y = rise 0 p y x) : ZeroTrace p := by
  have ht : Hom n (trace3 p) :=
    (hp.add (hp.comp H.yy third_hom H.zz)).add (hp.comp third_hom H.xx H.zz)
  have e (x y : ℚ) :
      (x+y)^2*trace3 p x y + (x-y)^2*trace3 p x (-y) = 0 := by
    have a := rise_difference h 0 x y
    rw [v x y] at a
    norm_num [scale,Nat.factorial] at a
    linear_combination 4 * a
  have u := ((H.xx.pow 2).mul ((H.xx.add H.yy).pow 2)).mul ht
  have per (x y z : ℚ) :
      (x+y)^2*((x+y)+y)^2*trace3 p (x+y) y = x^2*(x+y)^2*trace3 p x y := by
    have a := e (x+y) y
    rw [h.translate,add_sub_cancel_right] at a
    linear_combination (x+y)^2 * a
  intro x y
  change trace3 p x y = 0
  have z (a b : ℚ) : a^2*(a+b)^2*trace3 p a b = 0 := by
    have l := H.period u per a b 0
    simpa only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul] using l
  exact TasakaFour.SliceForm.Hom.cancel
    (f:=fun a b => a^2*(a+b)^2) ((H.xx.pow 2).mul ((H.xx.add H.yy).pow 2)) ht (a:=1) (b:=0) (by norm_num) z x y

theorem period_rise (h : Parity p) (v : ZeroTrace p) (r : ℕ) (x y : ℚ) :
    rise (r+1) p x y - rise (r+1) p y x = x^2*y^2*mark r p x y := by
  rw [rise_difference h,show trace3 p x y=0 from v x y,
    show trace3 p x (-y)=0 from v x (-y),mark]
  linear_combination p x y * split_weight r x y

#print axioms TasakaFour.Column.Series.first_period
#print axioms TasakaFour.Column.Series.period_rise
end
end TasakaFour.Column.Series
