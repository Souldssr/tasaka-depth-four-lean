import FourSquareDiagonal

/-! # The restriction to the full diagonal -/
namespace TasakaFour.Column.Square
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series
variable {n b r a i j k l : ℕ} {F G : Tensor} {P : Triple.Form}
variable {U : Q3} {d : ℕ}

def cube (U : Q3) (x : ℚ) :=
  U x x x - U 1 x x - U x 1 x - U x x 1 +
  U x 1 1 + U 1 x 1 + U 1 1 x - U 1 1 1

open Polynomial in
theorem cube_polynomial (w : H d U) :
    ∃ p : ℚ[X], (∀ x : ℚ, p.eval x = cube U x) ∧ p.derivative.eval 1 = 0 := by
  induction w with
  | zero => exact ⟨0,fun _ => by simp [cube],by simp⟩
  | atom a b c t h =>
    refine ⟨C t * ((Polynomial.X^a-1) * (Polynomial.X^b-1) * (Polynomial.X^c-1)),?_,?_⟩
    · intro x
      simp only [cube,eval_mul,eval_C,eval_sub,eval_pow,eval_X,eval_one,one_pow]
      ring
    simp [derivative_mul]
  | add _ _ ha hb =>
    obtain ⟨p,e,v⟩ := ha
    obtain ⟨q,f,u⟩ := hb
    refine ⟨p+q,?_,by simp [v,u]⟩
    intro x
    rw [eval_add,e,f]
    unfold cube
    ring

open Polynomial in
theorem total_zero (u : Total U) (w : H d U) (v : 0<d)
    (s : ∀ x y, U x y y = U y x x) (x : ℚ) : U x x x = 0 := by
  obtain ⟨p,r,e⟩ := cube_polynomial w
  have k (a : ℚ) : U a a a = a^d * U 1 1 1 := by simpa only [mul_one] using w.homog a 1 1 1
  have m : p = Polynomial.X^d * C (U 1 1 1) - C (U 1 1 1) := by
    apply Polynomial.funext
    intro a
    rw [r,cube,eval_sub,eval_mul,eval_pow,eval_X,eval_C,k,
      u.last a a 1,u.exch a 1 a,u.last 1 1 a,u.exch 1 a 1,s a 1]
    ring
  rw [m,derivative_sub,derivative_mul,derivative_X_pow] at e
  have a : (d : ℚ) ≠ 0 := by positivity
  simp [a] at e
  rw [k,e,mul_zero]

theorem symmetric_plane (h : System n F) (d b : ℕ) (v : 0<d) :
    ∃ U : Q3, H (2*d) U ∧ Total U ∧ PlaneForm (four d (tensor F b)) U ∧
      (∀ x y, U x y y = U y x x) ∧
      ∀ x, U x x x = 0 ∧ U x 0 0 = 0 ∧ U 0 x x = 0 := by
  obtain ⟨U,w,u,p⟩ := on_plane h d b
  have k := plane_diag h u p
  have z := total_zero u w (by omega) k
  refine ⟨U,w,u,p,k,?_⟩
  intro x
  have a := plane_axis u p (x/2)
  rw [show 2*(x/2)=x by ring,z] at a
  exact ⟨z x,a,(k _ _).trans a⟩

#print axioms TasakaFour.Column.Square.symmetric_plane
end
end TasakaFour.Column.Square
