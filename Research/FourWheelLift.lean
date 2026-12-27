import FourPlaneLift

/-! # The alternating trace of a two-letter slice -/
namespace TasakaFour.Column.Series
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery
variable {s n r k : ℕ} {P U : Triple.Form}
variable {f : Slice}

def wheel (r : ℕ) (f : Slice) : Q3 := fun x y z =>
  FaceConditions.encode r f x y + FaceConditions.encode r f y z +
    FaceConditions.encode r f z x

theorem encode_swap (h : ∀ i j, f i j = -f j i) (r : ℕ) (x y : ℚ) :
    FaceConditions.encode r f y x = -FaceConditions.encode r f x y := by
  rw [encode_rev,FaceConditions.encode,FaceConditions.encode,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [h (r-i) i,neg_div,neg_mul]

theorem encode_neg (r : ℕ) (f : Slice) (x y : ℚ) :
    FaceConditions.encode r f (-x) y = FaceConditions.encode r f x y := by
  simp only [FaceConditions.encode,pow_mul (-x) 2,neg_sq,pow_mul x 2]

theorem encode_hom (r : ℕ) (f : Slice) :
    H (2*r+4) (fun x y _ => FaceConditions.encode r f x y) := by
  apply H.sum _ (fun i x y _ => f i (r-i) / (scale i*scale (r-i)) *
    (x^(2*(i+1))*y^(2*(r-i+1))))
  intro i hi
  have := mem_range.mp hi
  simpa using H.atom (2*(i+1)) (2*(r-i+1)) 0 (f i (r-i)/(scale i*scale (r-i)))
    (show 2*(i+1)+2*(r-i+1)+0=2*r+4 by omega)

theorem lift_jump (h : ∀ i j, f i j = -f j i) (r : ℕ) (x y : ℚ) :
    FaceConditions.encode r (fun i j => jump j i (halves f)) x y =
    (FaceConditions.encode r f (x+y) y + FaceConditions.encode r f (x-y) y)/2 -
      FaceConditions.encode r f x y := by
  rw [← encode_jump,Period.shift]
  simp only [← halves_encode h]
  ring

theorem wedge_sum (h : ∀ i j, f i j = -f j i) (r : ℕ) (x y : ℚ) :
    FaceConditions.encode r (wedge f) x y =
      -FaceConditions.encode r f x y +
      FaceConditions.encode r (fun i j => jump j i (halves f)) y x -
      FaceConditions.encode r (fun i j => jump j i (halves f)) x y := by
  rw [encode_rev r (fun i j => jump j i (halves f)) x y]
  simp only [FaceConditions.encode,← sum_neg_distrib,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [wedge,halves_jump h,halves_jump h]
  ring

theorem wedge_lift (h : ∀ i j, f i j = -f j i) (r : ℕ) :
    Lift r (wedge f) (wheel r f) := by
  have m := encode_hom r f
  refine ⟨(m.add (m.comp H.yy H.zz H.xx)).add (m.comp H.zz H.xx H.yy),?_,?_,?_⟩
  · intro x y z
    unfold wheel
    rw [encode_swap h r x y,encode_swap h r y z,encode_swap h r z x]
    ring
  · intro x y z
    unfold wheel
    rw [encode_neg,encode_swap h r (-z) y,encode_neg,encode_swap h r y z,neg_neg]
  intro x y
  rw [wedge_sum h,lift_jump h,lift_jump h,add_comm y x,show y-x= -(x-y) by ring,encode_neg,
    encode_swap h r x y,encode_swap h r y (x+y),encode_swap h r y (x-y)]
  unfold wheel
  ring

#print axioms TasakaFour.Column.Series.wedge_lift
end
end TasakaFour.Column.Series
