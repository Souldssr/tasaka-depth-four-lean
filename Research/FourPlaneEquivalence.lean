import FourSystemPlane

/-! # Exactness of the equation on the sum-zero plane -/
namespace TasakaFour.Column.Series
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery
variable {s n r k : ℕ} {P U : Triple.Form}
variable {f : Slice} {R : Q3} {F : Tensor}

open Polynomial in
theorem encode_clear (z : ∀ x y, FaceConditions.encode r f x y = 0)
    (i j : ℕ) (ij : i+j=r) : f i j = 0 := by
  let M : ℚ[X] := ∑ t ∈ range (r+1),
    Polynomial.C (f t (r-t) / (scale t * scale (r-t))) * Polynomial.X^(2*(t+1))
  have e : M = 0 := by
    apply Polynomial.funext
    intro x
    simpa only [M,FaceConditions.encode,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,
      eval_zero,one_pow,mul_one] using z x 1
  have u := congrArg (fun q : ℚ[X] => q.coeff (2*(i+1))) e
  simp only [M,finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero] at u
  rw [sum_eq_single_of_mem i (mem_range.mpr (by omega)) (by
    intro a _ t
    split <;> first | rfl | omega),show r-i=j by omega,ite_eq_left rfl] at u
  exact (div_eq_zero_iff.mp u).resolve_right (mul_ne_zero (scale_ne i) (scale_ne j))

theorem Lift.clear (h : Lift r f R) (z : ∀ x y, R x y (x+y) = 0) (i j : ℕ) (ij : i+j=r) :
    f i j = 0 := by
  apply encode_clear (r:=r) _ i j ij
  intro x y
  have ev (a b c : ℚ) : R a (-b) c = R a b c := by rw [h.swap,h.even,h.swap a c b,neg_neg]
  have k := z x (-y)
  rw [ev,← sub_eq_add_neg] at k
  rw [← h.read,z,k]
  norm_num

theorem curve_plane_iff (p : Jacobi P) :
    (∀ x y a, curvature P x y a = 0) ↔
    ∀ r a x y, triPower (rotateThree P a) r x y (x+y) = 0 := by
  refine ⟨fun h => curve_plane p h,?_⟩
  intro h i j a
  by_cases v : i+j=0
  · simp [curvature,show i=0 by omega]
  exact (curvature_lift p (i+j-1) a).clear (h _ _) i j (by omega)

def PlaneEq (F : Tensor) : Prop := ∀ r a b x y,
    wheel (r+1) (fun i j => output F i j a b) x y (x+y) =
      two (fun i j => spread F r i j x y (x+y)) a b

theorem closed_iff_plane (h : ∀ i j k d, F i j k d = F i j d k)
    (p : ∀ d, Jacobi (fun i j k => F i j k d)) : ClosedEq F ↔ PlaneEq F := by
  have sk (a b i j : ℕ) : output F i j a b = -output F j i a b := by
    unfold output shear
    ring
  have t (r a b : ℕ) :=
    (wedge_lift (sk a b) (r+1)).sub (lift_two (F:=side F) (spread_lift h p r) a b)
  constructor
  · intro u r a b x y
    exact sub_eq_zero.mp ((t r a b).zero (fun i j _ => sub_eq_zero.mpr (u i j a b)) x y)
  intro u i j a b
  by_cases v : i+j=0
  · have e : output F 0 0 a b = 0 := neg_eq_self.mp (sk a b 0 0).symm
    simp [show i=0 by omega,show j=0 by omega,wedge,lowerSum,e,side,two,jump]
  apply sub_eq_zero.mp
  exact (t (i+j-1) a b).clear (fun x y => sub_eq_zero.mpr (u _ _ _ x y)) _ _ (by omega)

#print axioms TasakaFour.Column.Series.curve_plane_iff
#print axioms TasakaFour.Column.Series.closed_iff_plane
end
end TasakaFour.Column.Series
