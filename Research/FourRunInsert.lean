import FourBelowSurface

/-! # A three-letter equation with one raised input -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {A B C D m d r k : ℕ}

def threeRun (P : Triple.Form) (a x y : ℕ) : ℚ :=
  P x y a + jump a x (fun i j => P i j y) + jump a y (P x)

def increment (P : Triple.Form) : Triple.Form
  | 0, _, _ => 0
  | i+1, j, k => bin (i+1) i * P i j k

def insertOne (P : Triple.Form) : Triple.Form := fun i j k => P i j k + P j i k + P k i j

theorem run_sub (P W : Triple.Form) (a x y : ℕ) :
    threeRun (fun i j k => P i j k - W i j k) a x y =
      threeRun P a x y - threeRun W a x y := by
  simp only [threeRun,jump_sub]
  ring

theorem run_insert (P : Triple.Form) (a x y : ℕ) :
    threeRun (insertOne P) a x y = P a x y + two (P x) a y + two (P y) a x := by
  have f (y : ℕ) :
      jump a x (fun i j => insertOne P i j y) = jump a x (P y) := by
    apply jump_eq
    intro i j _
    unfold insertOne
    ring
  have v : jump a y (insertOne P x) = jump a y (P x) := by
    apply jump_eq
    intro i j _
    unfold insertOne
    ring
  rw [threeRun,f,v]
  unfold two insertOne
  ring

theorem first_at_gap (e : Vanishes (Z n) q) (p : Peaks q A (A+1) C D) (a x y : ℕ) :
    threeRun (values q A) a x y = increment (fun i => values q i (A+1)) a x y := by
  have v := move_all (equation_of_column e) (unbounded_box q) a A x y
  have z (i j : ℕ) (b : A < i ∨ A+1 < j) : values q i j x y = 0 := by
    by_contra ne
    have := p.val i j x y ne
    omega
  have u : jump a A (fun i j => values q i j x y) =
      -increment (fun i => values q i (A+1)) a x y := by
    cases a with
    | zero => simp [increment,jump]
    | succ a =>
      rw [jump_edge _ _ _ (fun i j b => (z i j (by omega)).trans (z j i (by omega)).symm),
        z (A+1) a (by omega),zero_sub,mul_neg,increment]
  rw [u] at v
  unfold threeRun
  linear_combination v

theorem run_inc (e : ∀ i j k, P i j k = P i k j)
    (t : ∀ i j k, P i j k = P j i k) (a x y : ℕ) :
    threeRun P a x y = P a x y := by
  rw [threeRun,jump_vanish (g:=fun i j => P i j y) (fun i j _ => t i j y),
    jump_vanish (g:=P x) (fun i j _ => e x i j),add_zero,add_zero,e,t]

#print axioms TasakaFour.Column.Curvature.run_insert
#print axioms TasakaFour.Column.Curvature.first_at_gap
end
end TasakaFour.Column.Curvature
