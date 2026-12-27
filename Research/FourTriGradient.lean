import FourHeadExtend

/-!
# Removing the initial row from a triangular Jacobi system

The initial row reflected about the shifted midpoint gives a
solution by itself. Subtracting it leaves only positive indices.
-/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P : Triple.Form}

/-- The initial row extended as a difference. -/
def gradient (P : Triple.Form) : Triple.Form := fun i j k =>
  P 0 j (i+k) - P 0 i (j+k)

def interior (P : Triple.Form) : Triple.Form := fun i j k => P i j k - gradient P i j k

theorem initial_reflect (p : TriJac s P) (x y : ℕ) :
    P 0 (x+1) y = P 0 (y+1) x := by
  have t := p.move 1 x y
  simp only [lowerSum,sum_range_one,tsub_zero,level,add_comm 1] at t
  exact mul_left_cancel₀ (adjacent_ne 0) t

theorem gradient_tri (p : TriJac s P) : TriJac s (gradient P) := by
  constructor
  · intro i j k ne
    by_contra b
    have z (a d : ℕ) (bad : a+d≠s) : P 0 a d = 0 :=
      not_not.mp fun e => bad (by have := p.wt _ _ _ e; omega)
    exact ne (by rw [gradient,z _ _ (by omega),z _ _ (by omega),sub_zero])
  · intro i j k
    unfold gradient
    ring
  · intro i j k
    unfold gradient
    rw [add_comm k i,add_comm k j,add_comm j i]
    ring
  intro a x y _
  have w : (∑ i ∈ range a, bin a i * P 0 (a+x-i) (i+y)) =
           ∑ i ∈ range a, bin a i * P 0 (a+y-i) (i+x) := by
    rw [← sum_range_reflect _ a]
    apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    rw [bin_rev a i h,show a+x-(a-1-i)=i+x+1 by omega,initial_reflect p,
        show a-1-i+y+1=a+y-i by omega]
  have e (i : ℕ) (hi : i ∈ range a) :
      gradient P i (a+x-i) y - gradient P i (a+y-i) x =
      P 0 (a+x-i) (i+y) - P 0 (a+y-i) (i+x) := by
    have := mem_range.mp hi
    rw [gradient,gradient,show a+x-i+y=a+y-i+x by omega]
    ring
  calc
    _ = ∑ i ∈ range a, bin a i * (P 0 (a+x-i) (i+y) - P 0 (a+y-i) (i+x)) :=
      sum_congr rfl fun i hi => by rw [e i hi]
    _ = 0 := by simp only [mul_sub,sum_sub_distrib,w,sub_self]

theorem interior_tri (p : TriJac s P) : TriJac s (interior P) := by
  have g := gradient_tri p
  constructor
  · intro i j k h
    by_contra z
    exact h (by rw [interior,not_not.mp (mt (p.wt i j k) z),
      not_not.mp (mt (g.wt i j k) z),sub_zero])
  · intro i j k
    rw [interior,interior,p.skew i j,g.skew i j]
    ring
  · intro i j k
    unfold interior
    linear_combination p.jac i j k - g.jac i j k
  intro a x y _
  have eq (Q : Triple.Form) (t : TriJac s Q) :
      (∑ u ∈ range a, bin a u * Q u (a+x-u) y) =
       ∑ u ∈ range a, bin a u * Q u (a+y-u) x := t.move _ _ _
  simp only [interior,mul_sub,sum_sub_distrib,eq P p,eq _ g,sub_self]

theorem interior_axes (p : TriJac s P) (i j : ℕ) :
    interior P 0 i j = 0 ∧ interior P i 0 j = 0 ∧ interior P i j 0 = 0 := by
  have z (i j : ℕ) : interior P 0 i j = 0 := by
    have t := neg_eq_self.mp (p.skew 0 0 (i+j)).symm
    rw [interior,gradient,zero_add,t,sub_zero,sub_self]
  have e := interior_tri p
  have t (i j : ℕ) : interior P i 0 j = 0 := by rw [e.skew,z,neg_zero]
  exact ⟨z _ _,t _ _,by simpa only [z,t,add_zero] using e.jac i j 0⟩

#print axioms TasakaFour.Column.Curvature.gradient_tri
#print axioms TasakaFour.Column.Curvature.interior_tri
#print axioms TasakaFour.Column.Curvature.interior_axes

end
end TasakaFour.Column.Curvature
