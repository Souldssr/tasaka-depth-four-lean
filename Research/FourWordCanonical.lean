import FourClosedRealized

/-! # Canonical realization of a solution, removing the flat part -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {A B C D m d r k : ℕ}
open LinearMap

theorem projection_fixed (u : flatSpace n) : project n u.val = u :=
  leftInverse_apply_of_inj (flatSpace n).ker_subtype u

theorem canonical (hq : Vanishes (Z n) q) :
    ∃! u : Rows n, Vanishes (Z n) u ∧ project n u = 0 ∧
      bracket (values u) = bracket (values q) := by
  let w := project n q
  have e : (Z n).mulVecLin w.val = 0 := mem_ker.mp w.property.2
  have b : allBrackets n w.val = 0 := mem_ker.mp w.property.1
  refine ⟨q-w.val,⟨?_,?_,?_⟩,?_⟩
  · rw [vanishes_iff,map_sub,vanishes_iff.mp hq,e,sub_zero]
  · rw [map_sub,projection_fixed]
    exact sub_self _
  · rw [bracket_equality,map_sub,b,sub_zero]
  rintro u ⟨hu,pu,bu⟩
  apply sub_eq_zero.mp
  apply project_zero
  · rw [vanishes_iff,map_sub,map_sub,vanishes_iff.mp hu,vanishes_iff.mp hq,e]
    simp
  · rw [map_sub,map_sub,pu,projection_fixed]
    simp [w]
  apply (allBrackets_zero _).mp
  rw [map_sub,map_sub,b,sub_zero,bracket_equality.mp bu,sub_self]

theorem closed_unique (w : ∀ i j k d, F i j k d ≠ 0 → i+j+k+d=n)
    (j : ∀ d, Jacobi (fun i j k => F i j k d))
    (h : ∀ i j k d, F i j k d = F i j d k) :
    ClosedEq F ↔ ∃! q : Rows n, Vanishes (Z n) q ∧ project n q = 0 ∧
      bracket (values q) = F := by
  rw [closed_realized w j h]
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact canonical hq
  intro c
  obtain ⟨q,hq,_,b⟩ := c.exists
  exact ⟨q,hq,b⟩

theorem System.realize (h : System n F) :
    ∃! q : Rows n, Vanishes (Z n) q ∧ project n q = 0 ∧ bracket (values q) = F :=
  (closed_unique h.wt h.jac h.sym).mp h.eqn

theorem WordSystem.system (h : WordSystem n G) : System n (delta G) := by
  have g := h.toPotential
  have c := g.closed_iff.mpr h.nil
  refine ⟨?_,g.jac,g.last,?_,g.closed_initial c,c⟩
  · intro i j k d ne
    by_contra z
    have e := not_ne_iff.mp (mt (h.wt i j k d) z)
    have a := not_ne_iff.mp (mt (h.wt j i k d) (by omega))
    exact ne (sub_eq_zero.mpr (e.trans a.symm))
  intro i j k d e a b
  exact sub_eq_zero.mpr (h.test i j k d e a b)

#print axioms TasakaFour.Column.Curvature.canonical
#print axioms TasakaFour.Column.Curvature.closed_unique
#print axioms TasakaFour.Column.Curvature.System.realize
#print axioms TasakaFour.Column.Curvature.WordSystem.system
end
end TasakaFour.Column.Curvature
