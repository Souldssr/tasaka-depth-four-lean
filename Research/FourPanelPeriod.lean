import FourPairDual
import BrownDifference

/-! # A two-variable period polynomial from symmetry of a weighted difference

The two pure powers are allowed. The symmetry removes the even part
of the three-term defect after multiplication by the square of x-y.
One more factor of x squared gives a polynomial periodic in x.
-/
namespace TasakaFour.Column.Period
noncomputable section
open BrownThree Finset
variable {r : ℕ} {g : Slice}

def form (r : ℕ) (g : Slice) (x y : ℚ) : ℚ :=
  ∑ l ∈ range (r+1), reflectPair g (r-l) l * (x^(2*(r-l)) * y^(2*l))

theorem skew (r : ℕ) (g : Slice) (x y : ℚ) : form r g x y = -form r g y x := by
  unfold form
  rw [← sum_range_reflect _ (r+1),← sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  simp only [show r+1-1-i=r-i by omega,show r-(r-i)=i by omega,reflectPair]
  rw [mul_comm (Moments.scale i)]
  ring

theorem evenX (r : ℕ) (g : Slice) (x y : ℚ) : form r g (-x) y = form r g x y := by
  simp only [form,pow_mul (-x) 2,neg_sq,pow_mul x 2]

theorem homogeneous (r : ℕ) (g : Slice) :
    H (2*r) (fun x y _ => form r g x y) := by
  unfold form
  apply H.sum _ (fun l x y _ => reflectPair g (r-l) l * (x^(2*(r-l)) * y^(2*l)))
  intro i hi
  have := mem_range.mp hi
  have e := H.mono (d := 2*r) (2*(r-i)) (2*i) 0 (by omega)
  simpa using e.scale (reflectPair g (r-i) i)

def shift (r : ℕ) (g : Slice) (x y : ℚ) :=
  ((x+y)^2 * form r g (x+y) y + (x-y)^2 * form r g (x-y) y)/2 -
    x^2 * form r g x y

def defect (r : ℕ) (g : Slice) (x y : ℚ) :=
  form r g x y - form r g (x-y) y - form r g x (x-y)

theorem weighted (eq : ∀ x y, shift r g x y = shift r g y x) (x y : ℚ) :
    x^2 * (x+y)^2 * defect r g (x+y) y =
    (x-y)^2 * x^2 * defect r g x y := by
  have e := eq x y
  unfold shift at e
  rw [add_comm y x,show y-x= -(x-y) by ring,neg_sq,evenX,skew r g (x+y) x,
    skew r g (x-y) x,skew r g y x] at e
  unfold defect
  rw [add_sub_cancel_right,skew r g (x+y) x]
  linear_combination 2*x^2 * e

theorem period (eq : ∀ x y, shift r g x y = shift r g y x) (x y : ℚ) :
    form r g x y = form r g (x-y) y + form r g x (x-y) := by
  have hom := homogeneous r g
  have hd : H (2*r) (fun a b _ => defect r g a b) :=
    (hom.sub (hom.comp (H.xx.sub H.yy) H.yy H.zz)).sub
      (hom.comp H.xx (H.xx.sub H.yy) H.zz)
  have hp := (((H.xx.sub H.yy).pow 2).mul (H.xx.pow 2)).mul hd
  have e := hp.period (fun a b _ => by simpa only [add_sub_cancel_right] using weighted eq a b) x y 0
  have d (a : ℚ) : form r g a a = 0 := by linarith [skew r g a a]
  by_cases hx : x=0
  · subst x
    rw [zero_sub,evenX,d,zero_add,skew r g 0 (-y),evenX,skew r g y 0,neg_neg]
  by_cases h : x=y
  · subst x
    rw [d,sub_self,skew r g 0 y,neg_add_cancel]
  have z : defect r g x y = 0 := by
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_mul] at e
    exact (mul_eq_zero.mp e).resolve_left
      (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr h)) (pow_ne_zero _ hx))
  unfold defect at z
  linarith

#print axioms TasakaFour.Column.Period.period
end
end TasakaFour.Column.Period
