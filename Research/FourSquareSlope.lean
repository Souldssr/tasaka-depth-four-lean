import FourSquareAlternant

/-! # First-order tests for polynomial functions on rational lines -/
namespace TasakaFour.Column.Square
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series
variable {n b r a i j k l : ℕ} {F G : Tensor} {P : Triple.Form}
variable {U S : Q3} {d : ℕ} {R : Q4}
open Polynomial

def Slope (f : ℚ → ℚ) (a : ℚ) : Prop :=
  ∃ P : ℚ[X], (∀ t, P.eval t = f t) ∧ P.derivative.eval 0 = a

namespace Slope
variable {f g : ℚ → ℚ} {x y : ℚ}

theorem unique (h : Slope f x) (k : Slope f y) : x=y := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨q,hq,w⟩ := k
  have u : p=q := Polynomial.funext (fun t => (hp t).trans (hq t).symm)
  rwa [u,w,eq_comm] at e

theorem add (h : Slope f x) (k : Slope g y) : Slope (fun t => f t + g t) (x+y) := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨q,hq,w⟩ := k
  exact ⟨p+q,by simp [hp,hq],by simp [e,w]⟩

theorem sub (h : Slope f x) (k : Slope g y) : Slope (fun t => f t - g t) (x-y) := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨q,hq,w⟩ := k
  exact ⟨p-q,by simp [hp,hq],by simp [e,w]⟩

theorem mul (h : Slope f x) (k : Slope g y) :
    Slope (fun t => f t * g t) (x*g 0 + f 0*y) := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨q,hq,w⟩ := k
  exact ⟨p*q,by simp [hp,hq],by simp [derivative_mul,e,w,hp,hq]⟩

theorem cn (x : ℚ) : Slope (fun _ => x) 0 := ⟨C x,by simp,by simp⟩

theorem affine (x y : ℚ) : Slope (fun t => x+t*y) y :=
  ⟨C x + Polynomial.X * C y,by intro t; simp; ring,by simp [derivative_mul]⟩

theorem power (n : ℕ) (x y : ℚ) :
    Slope (fun t => (x+t*y)^n) (n*x^(n-1)*y) := by
  refine ⟨(C x + Polynomial.X * C y)^n,by intro t; simp; ring,?_⟩
  simp [derivative_pow,derivative_mul]

theorem constant_of_shift {p : ℚ[X]} (hp : ∀ t, p.eval t = f t)
    (h : ∀ a, Slope (fun t => f (a+t)) 0) (u : ℚ) : f u = f 0 := by
  have z : p.derivative = 0 := by
    apply Polynomial.funext
    intro a
    rw [eval_zero]
    apply Slope.unique _ (h a)
    exact ⟨p.comp (C a + Polynomial.X),by simp [eval_comp,hp],
      by simp [derivative_comp,eval_comp]⟩
  rw [← hp,← hp,eq_C_of_derivative_eq_zero z,eval_C,eval_C]

end Slope

theorem slopes (h : H d U) (x y z : ℚ) :
    ∃ a b c : ℚ, ∀ r s v : ℚ, Slope (fun t => U (x+t*r) (y+t*s) (z+t*v)) (a*r+b*s+c*v) := by
  induction h with
  | zero => exact ⟨0,0,0,fun _ _ _ => by simpa using Slope.cn 0⟩
  | atom i j k w e =>
    refine ⟨w*(i*x^(i-1)*(y^j*z^k)),w*(x^i*(j*y^(j-1)*z^k)),w*(x^i*(y^j*(k*z^(k-1)))),?_⟩
    intro r s v
    dsimp only
    convert (Slope.cn w).mul ((Slope.power i x r).mul
      ((Slope.power j y s).mul (Slope.power k z v))) using 1
    ring
  | add _ _ ih jh =>
    obtain ⟨a,b,c,u⟩ := ih
    obtain ⟨i,j,k,g⟩ := jh
    refine ⟨a+i,b+j,c+k,?_⟩
    intro r s v
    convert (u r s v).add (g r s v) using 1
    ring

#print axioms TasakaFour.Column.Square.slopes
end
end TasakaFour.Column.Square
