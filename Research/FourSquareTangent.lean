import FourSquareSlope

/-! # Symmetry of the first derivatives -/
namespace TasakaFour.Column.Square
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series
variable {n b r a i j k l : ℕ} {F G : Tensor} {P : Triple.Form}
variable {U S : Q3} {d : ℕ} {R : Q4}

theorem tangent_const (D : ℚ → ℚ → ℚ) (q : H d (fun x y _ => D x y))
    (h : ∀ x y, ∃ a, Slope (fun t => D (x+t) y) a ∧ Slope (fun t => D x (y+t)) a)
    (z : ∀ y, D 0 y = 0) (x y : ℚ) : D x y = 0 := by
  have m (u v : ℚ) : Slope (fun t => D (u+t) (v-t)) 0 := by
    obtain ⟨a,b,c,k⟩ := slopes q u v 0
    obtain ⟨r,l,n⟩ := h u v
    have e : a=r := Slope.unique (by simpa using k 1 0 0) l
    have f : b=r := Slope.unique (by simpa using k 0 1 0) n
    simpa [e,f,sub_eq_add_neg] using k 1 (-1) 0
  obtain ⟨P,r⟩ := q.line 0 (x+y) 0 1 (-1) 0
  have s (t : ℚ) : P.eval t = D t (x+y-t) := by simpa [sub_eq_add_neg] using r t
  have g (a : ℚ) : Slope (fun t => D (a+t) (x+y-(a+t))) 0 := by
    simpa only [sub_sub] using m a (x+y-a)
  simpa only [add_sub_cancel_left,sub_zero,z] using
    Slope.constant_of_shift (f:=fun t => D t (x+y-t)) s g x

def branch (U : Q3) (k : ℕ) (x y t : ℚ) :=
  (x+t)^k * U (2*x+y+t) (y+t) (y-t)

def center (U : Q3) (k : ℕ) (x y : ℚ) :=
  (x*y)^k * branch U k x y 0

theorem center_h (u : H d U) (k : ℕ) :
    H ((k+k)+(k+d)) (fun x y _ => center U k x y) := by
  have l : H 1 (fun x y (_ : ℚ) => 2*x+y) := (H.xx.scale 2).add H.yy
  simp only [center,branch,add_zero,sub_zero,mul_pow]
  exact ((H.xx.pow k).mul (H.yy.pow k)).mul ((H.xx.pow k).mul (u.comp l H.yy H.yy))

theorem branch_slope (u : Total U) (v : H d U) (k : ℕ) (x y : ℚ) :
    ∃ a, Slope (branch U k x y) a ∧
      Slope (fun t => center U k (x+t) y) (2*(x*y)^k * a) := by
  obtain ⟨a,b,c,h⟩ := slopes v (2*x+y) y y
  have e := h 1 1 (-1)
  have f := h 1 (-1) 1
  have r : a*1+b*1+c*(-1)=a*1+b*(-1)+c*1 :=
    Slope.unique e (by
      convert f using 1
      funext t
      rw [u.last])
  have m : Slope (fun t => U (2*x+y+t) (y+t) (y-t)) a := by
    rw [show a=a*1+b*1+c*(-1) by linarith]
    simpa only [mul_one,mul_neg_one,sub_eq_add_neg] using e
  have p : Slope (fun t => (x+t)^k) (k*x^(k-1)) := by simpa using Slope.power k x 1
  have s : Slope (fun t => U (2*(x+t)+y) y y) (2*a) := by
    convert h 2 0 0 using 1
    · funext t
      congr 1 <;> ring
    ring
  refine ⟨_,p.mul m,?_⟩
  simp only [center,branch,add_zero,sub_zero,mul_pow]
  convert (p.mul (Slope.cn (y^k))).mul (p.mul s) using 1
  ring

#print axioms TasakaFour.Column.Square.tangent_const
#print axioms TasakaFour.Column.Square.branch_slope
end
end TasakaFour.Column.Square
