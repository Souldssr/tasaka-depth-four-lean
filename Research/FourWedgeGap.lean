import FourSparseTrace
import FourWheelLift

/-! # A period cannot be confined to the two outer thirds -/
namespace TasakaFour.Column.Series
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery
variable {s n r k : ℕ} {P U : Triple.Form}
open Polynomial TasakaFour.Lacuna
variable {h : ℕ} {f : Slice}

def shortPart (h : ℕ) (f : Slice) : Slice := fun i j => if i≤h then f i j else 0

def shortCode (r : ℕ) (f : Slice) (i : ℕ) := f i (r-i) / (scale i * scale (r-i))

theorem short_eval (hr : h ≤ r) (f : Slice) (u v : ℚ[X]) (x : ℚ) :
    (spoke h r (shortCode r f) u v).eval x =
    FaceConditions.encode r (shortPart h f) (u.eval x) (v.eval x) := by
  simp only [spoke,eval_finsetSum,eval_mul,eval_pow,eval_C,shortCode,FaceConditions.encode]
  trans ∑ i ∈ range (h+1), shortPart h f i (r-i) / (scale i * scale (r-i)) *
      ((u.eval x)^(2*(i+1)) * (v.eval x)^(2*(r-i+1)))
  · apply sum_congr rfl
    intro i hi
    rw [shortPart,ite_eq_left (by have := mem_range.mp hi; omega)]
  apply sum_subset (range_mono (by omega))
  intro i _ hi
  have := mt mem_range.mpr hi
  rw [shortPart,ite_eq_right (by omega),zero_div,zero_mul]

theorem short_diff (hr : 3*h+2 ≤ r) (a : ∀ i j, f i j = -f j i)
    (z : ∀ i j, i+j=r → h < i → h < j → f i j = 0) (x y : ℚ) :
    FaceConditions.encode r f x y =
      FaceConditions.encode r (shortPart h f) x y - FaceConditions.encode r (shortPart h f) y x := by
  rw [encode_rev r (shortPart h f) x y]
  simp only [FaceConditions.encode,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  have v : f i (r-i) = shortPart h f i (r-i) - shortPart h f (r-i) i := by
    unfold shortPart
    split_ifs
    · omega
    · simp
    · rw [zero_sub,a i]
    rw [z _ _ (by omega) (by omega) (by omega),sub_zero]
  rw [v,sub_div,sub_mul]

theorem wedge_gap (hr : 3*h+2 ≤ r) (a : ∀ i j, f i j = -f j i)
    (z : ∀ i j, i+j=r → h < i → h < j → f i j = 0)
    (p : ∀ i j, i+j=r → wedge f i j = 0) :
    ∀ i j, i+j=r → f i j = 0 := by
  have l : ∀ i ≤ h, shortCode r f i = 0 := by
    apply simple_zero hr
    apply Polynomial.funext
    intro x
    have m := (wedge_lift a r).zero p x 1
    unfold wheel at m
    rw [short_diff hr a z x 1,short_diff hr a z 1 (x+1),
      short_diff hr a z (x+1) x] at m
    simp only [eval_add,eval_sub,eval_zero,short_eval (by omega : h≤r),eval_one,eval_X]
    exact m
  have y (i j : ℕ) (e : i+j=r) (b : i≤h) : f i j = 0 := by
    have v := l i b
    rw [shortCode,show r-i=j by omega] at v
    exact (div_eq_zero_iff.mp v).resolve_right (mul_ne_zero (scale_ne _) (scale_ne _))
  intro i j e
  rcases le_or_gt i h with u|u
  · exact y i j e u
  rcases le_or_gt j h with v|v
  · rw [a,y j i (by omega) v,neg_zero]
  exact z i j e u v

#print axioms TasakaFour.Column.Series.wedge_gap
end
end TasakaFour.Column.Series
