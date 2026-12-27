import FourHeadWeight

/-! # The two independent three-variable conditions at a strict first maximum -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {m r : ℕ}

/-- The final difference on the first slice. -/
def finalDiff (f : Tensor) (m : ℕ) : Triple.Form := fun i j k => f m k i j - f m k j i

/-- The negative of the Lie values on the first slice. -/
def marked (f : Tensor) (m : ℕ) : Triple.Form := fun i j k => -backComm f i j k m

theorem marked_jac (f : Tensor) (m : ℕ) : Jacobi (marked f m) := back_jac _ _

theorem marked_eq (f : Tensor) (m i j k : ℕ) :
    marked f m i j k = finalDiff f m i j k - lead f m i j k := by
  unfold marked finalDiff lead backComm
  ring

structure Node (P : Triple.Form) : Prop extends Jacobi P where
  curve : ∀ i j k, curvature P i j k = 0
  period : ∀ i j k, wedge (level (shear P) k) i j = 0

namespace Head
variable (p : Head f m)
include p

theorem final_eq (i j k : ℕ) :
    finalDiff f m i j k = f k m i j - f k m j i := by
  have e := p.symmetric k i j
  unfold cutFirst at e
  unfold finalDiff
  linear_combination e

theorem sum_marked (a x y : ℕ) :
    lowerSum (level (marked f m) y) a x = f y m x a - cutFirst f m x y a := by
  rw [p.identity]
  have e := two_lowerSum (p.lines y) a x
  simp only [level,marked_eq,p.final_eq,lowerSum,mul_sub,sum_sub_distrib] at e ⊢
  rw [e]

theorem shear_eq (i j k : ℕ) :
    shear (marked f m) i j k = finalDiff f m i j k := by
  have e := shear_diff (marked_jac f m) i j k
  rw [marked_eq] at e
  change _ = lowerSum (level (marked f m) i) k j - lowerSum (level (marked f m) j) k i at e
  rw [p.sum_marked,p.sum_marked] at e
  unfold cutFirst lead at e
  linear_combination e

theorem node : Node (marked f m) := by
  refine ⟨marked_jac _ _,?_,?_⟩
  · apply (split_iff_curve (marked_jac f m)).mp
    have e : (fun i j k => shear (marked f m) i j k - marked f m i j k) = lead f m := by
      funext i j k
      rw [p.shear_eq,marked_eq,sub_sub_cancel]
    rw [e]
    exact p.split
  intro i j k
  have h : level (shear (marked f m)) k = fun x y => f k m x y - f k m y x := by
    funext x y
    rw [level,p.shear_eq,p.final_eq]
  rw [h,wedge_two (fun x y => f k m x y),p.lines,p.lines,sub_zero]

theorem of_marked_zero (h : ∀ i j k, marked f m i j k = 0) (i j k : ℕ) :
    f m i j k = 0 ∧ f i m j k = 0 := by
  apply p.zero _ i j k
  intro x y a
  have e := shear_diff (marked_jac f m) x y a
  rw [p.shear_eq] at e
  simp only [h,lowerSum,mul_zero,sum_const_zero,sub_zero] at e
  have v := h x y a
  rw [marked_eq,e,zero_sub,neg_eq_zero] at v
  exact v

end Head

#print axioms TasakaFour.Column.Curvature.Head.shear_eq
#print axioms TasakaFour.Column.Curvature.Head.node
#print axioms TasakaFour.Column.Curvature.Head.of_marked_zero
end
end TasakaFour.Column.Curvature
