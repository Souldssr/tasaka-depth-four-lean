import FourPeriodSeparation

/-! # Injectivity on the row at third index one under the symmetric table test -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {m : ℕ}

def changeRow (P : Triple.Form) : Triple.Form :=
  fun i j k => shear P i j k - P i j k

theorem Jacobi.tri_iff (p : Jacobi P) (w : ∀ i j k, P i j k ≠ 0 → i+j+k=s) :
    TriJac s P ↔ shear P = P := by
  constructor
  · intro t
    funext i j k
    apply sub_eq_zero.mp
    rw [shear_diff p]
    exact sub_eq_zero.mpr (t.move _ _ _)
  intro t
  refine ⟨w,p.swap,p.cycle,?_⟩
  intro a x y _
  have d := shear_diff p x y a
  rw [t,sub_self] at d
  simp only [mul_sub,sum_sub_distrib]
  exact sub_eq_zero.mpr (sub_eq_zero.mp d.symm).symm

theorem Jacobi.tri_of_rigid (p : Jacobi P) (w : ∀ i j k, P i j k ≠ 0 → i+j+k=n+1)
    (c : ∀ i j k, curvature P i j k = 0) (r : SplitTable.Rigid n)
    (z : ∀ i j, changeRow P i j 1 = 0) : TriJac (n+1) P := by
  have a : Split (changeRow P) := (split_iff_curve p).mpr c
  apply (p.tri_iff w).mpr
  funext i j k
  by_cases h : i+j+k=n+1
  · exact sub_eq_zero.mp (SplitTable.determined a r z i j k h)
  have off (x y z : ℕ) (v : x+y+z=i+j+k) : P x y z = 0 :=
    not_not.mp fun t => h (v.symm.trans (w _ _ _ t))
  rw [shear_off p _ _ _ off,off i j k rfl]

theorem Hollow.tri_of_rigid (p : Hollow (n+1) P) (r : SplitTable.Rigid n) :
    TriJac (n+1) P := by
  refine p.toJacobi.tri_of_rigid p.wt p.curve r ?_
  intro i j
  rw [changeRow,shear_diff p.toJacobi]
  simp only [lowerSum,sum_range_one,p.axes _ _ _ (Or.inl rfl),mul_zero,sub_zero]

theorem Node.point_detect (p : Node P) (w : ∀ i j k, P i j k ≠ 0 → i+j+k=n+1)
    (r : SplitTable.Rigid n) (z : ∀ i j, changeRow P i j 1 = 0) :
    ∀ i j k, P i j k = 0 := by
  have u := p.toJacobi.tri_of_rigid w p.curve r z
  apply tri_period_zero u
  rw [← (p.toJacobi.tri_iff w).mp u]
  exact p.period

#print axioms TasakaFour.Column.Curvature.Hollow.tri_of_rigid
#print axioms TasakaFour.Column.Curvature.Node.point_detect
end
end TasakaFour.Column.Curvature
