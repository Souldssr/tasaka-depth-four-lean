import FourSquareRestriction

/-! # Values with repeated arguments -/
namespace TasakaFour.Column.Square
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series
variable {n b r a i j k l : ℕ} {F G : Tensor} {P : Triple.Form}
variable {U : Q3} {d : ℕ}

theorem plane_diag (h : System n F) (u : Total U)
    (p : PlaneForm (four d (tensor F b)) U) (x y : ℚ) :
    U x y y = U y x x := by
  let R := four d (tensor F b)
  have e (v w : ℚ) : R v (-v) w (-w) = 0 := by
    have z := (four_law h d b).1 v v w w
    have m : R v (-v) w (-w) = R v v w w := by simp only [R,four,tri,pile,mono_neg]
    exact m.trans (neg_eq_self.mp z.symm)
  let v := (x+y)/2
  let w := (x-y)/2
  have t := p v w (-v) (-w) (by ring)
  unfold R at e
  rw [e,show v+w=x by unfold v w; ring,show v-w=y by unfold v w; ring,
    show -v- -w= -y by unfold v w; ring,show v+ -w=y by unfold v w; ring,
    show v- -w=x by unfold v w; ring,show -v-w= -x by unfold v w; ring,u.trd,u.trd] at t
  exact sub_eq_zero.mp t.symm

theorem zero_pair (F : Tensor) (b d : ℕ) (v w : ℚ) :
    four d (tensor F b) v 0 w 0 = 0 := by
  rw [four_band,band]
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  by_cases t : j=0
  · subst j
    have c (n : ℕ) : pairEval n (tensor F b i 0) w 0 = 0 := by
      rw [pairEval]
      apply sum_eq_zero
      intro k _
      by_cases t : n-k=0
      · rw [t,show tensor F b i 0 k 0=0 by cases i <;> cases k <;> simp [tensor,extend],
          zero_mul,zero_mul]
      simp [mono,zero_pow (by omega : 2*(n-k)≠0)]
    rw [c,zero_mul,zero_mul]
  simp [mono,zero_pow (by omega : 2*j≠0)]

theorem plane_axis (u : Total U)
    (p : PlaneForm (four d (tensor F b)) U) (x : ℚ) : U (2*x) 0 0 = U x x x := by
  have t := p x (-x) 0 0 (by ring)
  rw [zero_pair,add_neg_cancel,show x- -x=2*x by ring,sub_zero,add_zero,sub_zero,
    zero_sub,neg_neg,u.exch 0 (2*x)] at t
  exact sub_eq_zero.mp t.symm

#print axioms TasakaFour.Column.Square.plane_diag
#print axioms TasakaFour.Column.Square.plane_axis
end
end TasakaFour.Column.Square
