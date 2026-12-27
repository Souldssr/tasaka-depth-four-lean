import FourTopEncode
import FourCycleMatch

/-! # Passing from the highest slice to cyclic polynomials -/
namespace TasakaFour.Column.FaceConditions
noncomputable section
open Finset Moments
open TasakaFour.SliceForm (Hom Parity ZeroTrace slide BinaryLaw)
variable {s r i j : ℕ} {w f : Slice}


theorem form_parity (r : ℕ) (g : Slice) : Parity (Period.form r g) :=
  ⟨Period.evenX r g,Period.skew r g⟩

theorem form_trace (h : ∀ x y, Period.shift r f x y = Period.shift r f y x) :
    ZeroTrace (Period.form r f) := by
  intro x y
  have p := form_parity r f
  have t := Period.period h x (-y)
  rw [sub_neg_eq_add,p.ev,p.ev] at t
  rw [show -x-y= -(x+y) by ring,p.ev,p.even,p.skew y (x+y),p.skew (x+y) x]
  linarith

theorem shift_sym (hs : ∀ i j, bin (i+1) i * lowerSum f (j+1) i =
      bin (j+1) j * lowerSum f (i+1) j) (e : ∀ i j, f i j = -f j i)
    (r : ℕ) : ∀ x y, Period.shift r (halves f) x y = Period.shift r (halves f) y x := by
  cases r with
  | zero => simp [Period.expand]
  | succ r =>
    apply Period.shift_of_pal
    intro i j ij
    rw [Period.coeff_jump _ ij,Period.coeff_jump _ (i:=j) (j:=i) (by omega),
      halves_jump e,halves_jump e]
    apply (div_eq_div_iff (mul_ne_zero (scale_ne _) (scale_ne _))
      (mul_ne_zero (scale_ne _) (scale_ne _))).mpr
    have c (a : ℕ) : scale (a+1) = 2*bin (a+1) a*scale a := by
      linear_combination -2 * bin_adjacent a
    rw [c i,c j]
    linear_combination -2 * scale i * scale j * hs i j

namespace TopSystem
variable (p : TopSystem (r+1) w f)
include p

theorem mixed (x y : ℚ) :
    -12 * (Period.shift (r+1) w x y - Period.shift (r+1) w y x) =
      6*x^2*y^2*Period.form r (halves f) x y + (y^2-x^2)*Period.shift r (halves f) x y := by
  let a : Slice := fun i j => w i (j+1)/bin (j+1) j
  let b : Slice := fun i j => lowerSum f j i
  have h : 6 * (encode r a x y - encode r a y x) =
      6 * encode r f x y + encode r b y x - encode r b x y := by
    rw [encode_rev r a x y,encode_rev r b x y]
    simp only [encode,← sum_sub_distrib,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold a b
    linear_combination (x^(2*(i+1))*y^(2*(r-i+1))) / (scale i*scale (r-i)) * p.eq i (r-i)
  have t := halves_sum p.skew r y x
  rw [shift_sym p.sym p.skew r y x] at t
  unfold a b at h
  linear_combination h - 6 * shift_two p.ker r x y + 6 * shift_two p.ker r y x -
    6 * halves_encode p.skew r x y + t - halves_sum p.skew r x y

theorem vanish_form (hr : 4 ≤ r) (hz : Period.form r (halves f) 0 1 = 0) :
    ∀ x y, Period.form r (halves f) x y = 0 := by
  let n := 2*(r-3)+1
  have h := form_parity r (halves f)
  have t := form_trace (shift_sym p.sym p.skew r)
  have g := form_parity (r+1) w
  have e : BinaryLaw (Period.form (r+1) w) := binary_lift p.ker (r+1)
  have hg : Hom (2*(r+1)) (Period.form (r+1) w) := Period.homogeneous _ _
  have hp : Hom (2*r) (Period.form r (halves f)) := Period.homogeneous _ _
  have a := e.trace g hg
  have J := SliceForm.joint_match h t g hg e p.mixed
  have l := SliceForm.lift_hom hg
  rw [show 2*(r+1)+4=2*r+6 by omega] at l
  have H := SliceForm.joint_hom hp l
  rw [show 2*r+7=n+12 by unfold n; omega] at H
  rw [show 2*r=n+5 by unfold n; omega] at hp
  exact J.vanish (n:=n) (k:=r-3) rfl (by omega) hp H
    (SliceForm.joint_cycle h g.lifted t a) (SliceForm.joint_sym h g.lifted t a) hz h.even t

#print axioms TasakaFour.Column.FaceConditions.TopSystem.mixed
#print axioms TasakaFour.Column.FaceConditions.TopSystem.vanish_form

end TopSystem

end
end TasakaFour.Column.FaceConditions
