import FourReadingBoundary

/-! # Recovering an affine derivative from its two translated values -/
namespace TasakaFour.Column.Pentagon
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series Square
variable {f g : Bi} {a b s t : ℚ}
variable {F G : Tensor} {n i j k l r d : ℕ}
variable {U : Q3}

theorem slope_y (h : H d U) (s : ℚ) :
    ∃ D : ℚ → ℚ, Along D ∧ ∀ x, Slope (fun t => U x (s+t) 1) (D x) := by
  induction h with
  | zero => exact ⟨_,Along.cn 0,fun _ => Slope.cn 0⟩
  | atom i j k w e =>
    refine ⟨_,(Along.cn (w*(j*s^(j-1)))).mul (Along.coord.pow i),?_⟩
    intro x
    convert (Slope.cn (w*x^i)).mul (Slope.power j s 1) using 1
    · funext t
      simp
      ring
    ring
  | add _ _ ih jh =>
    obtain ⟨D,p,v⟩ := ih
    obtain ⟨E,q,w⟩ := jh
    exact ⟨_,p.add q,fun x => (v x).add (w x)⟩

theorem shift_slope (h : H d U) (hs : s≠0) (v : ∀ x, U x s 1 = 0)
    (z : ∀ y, U 0 y 1 = 0)
    (m : ∀ x, Slope (fun t => U (x+s) (s+t) 1 - U (x-t) (s+t) 1) 0)
    (x : ℚ) : Slope (fun t => U x (s+t) 1) 0 := by
  obtain ⟨D,p,w⟩ := slope_y h s
  have per (u : ℚ) : D (u+s) = D u := by
    obtain ⟨a,b,c,g⟩ := slopes h u s 1
    have f : a = 0 := by
      apply Slope.unique (f:=fun t => U (u+t) s 1)
      · simpa using g 1 0 0
      · simpa [v] using Slope.cn 0
    have e : b = D u := Slope.unique (by simpa using g 0 1 0) (w u)
    have q : Slope (fun t => U (u-t) (s+t) 1) (D u) := by
      simpa [f,e,sub_eq_add_neg] using g (-1) 1 0
    exact sub_eq_zero.mp (Slope.unique ((w _).sub q) (m u))
  have b : D 0 = 0 := (w 0).unique (by simpa [z] using Slope.cn 0)
  simpa only [p.fixed hs per x 0,b] using w x

theorem crease (h : H d U) (w : ∀ x, U x (s-x) 1 = 0)
    (v : ∀ x, U x (s+x) 1 = 0) :
    Slope (fun t => U 0 (s+t) 1) 0 := by
  obtain ⟨a,b,c,g⟩ := slopes h 0 s 1
  have e : a+b=0 := by
    have p : Slope (fun t => U t (s+t) 1) (a+b) := by simpa using g 1 1 0
    exact p.unique (by simpa [v] using Slope.cn 0)
  have f : a-b=0 := by
    have p : Slope (fun t => U t (s-t) 1) (a-b) := by
      simpa [sub_eq_add_neg] using g 1 (-1) 0
    exact p.unique (by simpa [w] using Slope.cn 0)
  simpa [show b=0 by linarith] using g 0 1 0

#print axioms TasakaFour.Column.Pentagon.shift_slope
#print axioms TasakaFour.Column.Pentagon.crease
end
end TasakaFour.Column.Pentagon
