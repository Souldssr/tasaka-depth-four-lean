import FourCurvePower

/-! # Removing the projection on the argument x+y -/
namespace TasakaFour.Column.Series
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery
variable {s n r k : ℕ} {P U : Triple.Form}

theorem curve_power (P : Triple.Form) (r a : ℕ) (x y : ℚ) :
    let T := triPower (rotateThree P a) r
    (T x y (x+y) + T x y (x-y))/2 - T x y x - T x y y =
      x^2*y^2 * ∑ b ∈ range (r+2),
        curvature P b (r+1-b) a * atom b x * atom (r+1-b) y := by
  dsimp only
  rw [curve_coeff]
  simp only [triPower,← sum_add_distrib,sum_div,← sum_sub_distrib]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  let k := r-i-j
  let c := rotateThree P a i j k * divided i x * divided j y
  calc
    _ = c * ((divided k (x+y)+divided k (x-y))/2 - divided k x - divided k y) := by
      unfold c k
      ring
    _ = _ := by rw [divide_add]; unfold c k divided; ring

theorem curve_even (p : Jacobi P)
    (v : ∀ x y a, curvature P x y a = 0) (r a : ℕ) (x y : ℚ) :
    triPower (rotateThree P a) r x y (x+y) = -triPower (rotateThree P a) r x y (x-y) := by
  have t := curve_power P r a x y
  obtain ⟨u,w⟩ := power_diag (skewer_rotate p a) r x y
  simp only [u,w,v,zero_mul,mul_zero,sum_const_zero] at t
  linarith

open Polynomial in
theorem skew_plane (h : skewer U)
    (v : ∀ x y : ℚ, triPower U r x y (x+y) = -triPower U r x y (x-y)) (x y : ℚ) :
    triPower U r x y (x+y) = 0 := by
  by_cases hx : x=0
  · subst x
    simpa only [zero_add] using (power_diag h r 0 y).2
  have period (z : ℚ) : triPower U r x (x+z) (x+(x+z)) = triPower U r x z (x+z) := by
    rw [v,show x-(x+z)= -z by ring]
    have e : triPower U r x (x+z) (-z) = triPower U r x (x+z) z := by
      simp only [triPower,divided_neg]
    rw [e,triPower_last h,neg_neg]
  have zero (m : ℕ) : triPower U r x (m*x) (x+m*x) = 0 := by
    induction m with
    | zero => simp only [Nat.cast_zero,zero_mul,add_zero,(power_diag h r x 0).1]
    | succ m ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add_comm _ x,period,ih]
  let B : ℚ[X] := ∑ i ∈ range (r+1), ∑ j ∈ range (r-i+1),
    Polynomial.C (U i j (r-i-j) * divided i x) * (Polynomial.X^2 * (Polynomial.X^(2*j) * Polynomial.C ((scale j)⁻¹))) *
    ((Polynomial.C x + Polynomial.X)^2 * ((Polynomial.C x + Polynomial.X)^(2*(r-i-j)) * Polynomial.C ((scale (r-i-j))⁻¹)))
  have e (t : ℚ) : B.eval t = triPower U r x t (x+t) := by
    simp only [B,triPower,divided,atom,div_eq_mul_inv,eval_finsetSum,eval_mul,eval_pow,eval_add,
      eval_C,eval_X]
  have b : B = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have f : Function.Injective (fun i : ℕ => (i:ℚ)*x) := by
      intro i j g
      exact_mod_cast mul_right_cancel₀ hx g
    apply (Set.infinite_range_of_injective f).mono
    rintro _ ⟨i,rfl⟩
    exact (e _).trans (zero i)
  rw [← e,b,eval_zero]

theorem curve_plane (p : Jacobi P) (v : ∀ x y a, curvature P x y a = 0)
    (r a : ℕ) (x y : ℚ) :
    triPower (rotateThree P a) r x y (x+y) = 0 :=
  skew_plane (skewer_rotate p a) (curve_even p v r a) x y

#print axioms TasakaFour.Column.Series.curve_plane
end
end TasakaFour.Column.Series
