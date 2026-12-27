import FourCrownFactor

/-! What survives after division on the paired plane. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

def ridge (f : Tri) (b c : ℂ) := (b-c)*f (b+c) b c

theorem Frame.pair_eq (h : Frame f) (b c : ℂ) :
    4*lead f b c 0 b c = ridge f b c + ridge f b (-c) := by
  have a := h.diff b (-c)
  rw [sub_neg_eq_add] at a
  simp only [lead,around,sub_zero,add_zero,ridge,h.diff,a,sub_neg_eq_add,← sub_eq_add_neg b c]
  ring

theorem shell_ridge (b c : ℂ) :
    ridge shell b c =
      4*(b*c)^3*(b^2-c^2)^2*(4*b^2-c^2)*(b^2-4*c^2) := by
  unfold ridge shell disc fence
  ring

theorem shell_paired (b c : ℂ) : lead shell b c 0 b c = 0 := by
  have e := shell_frame.pair_eq b c
  rw [shell_ridge,shell_ridge] at e
  linear_combination e/4

theorem Leader.ridge_even (h : Leader f) (p : Poly3 g)
    (e : ∀ t x y, f t x y = shell t x y * g t x y) (b c : ℂ) :
    g (b+c) b c = g (b-c) b (-c) := by
  let a : Four := fun i => i 0
  let d : Four := fun i => i 1
  have u : Poly a := Poly.var 0
  have v : Poly d := Poly.var 1
  apply sub_eq_zero.mp
  refine Poly.cancel ((u.sub v).mul (shell_poly _ _ _ (u.add v) u v))
    ((p _ _ _ (u.add v) u v).sub (p _ _ _ (u.sub v) u v.neg))
    ![1,3,0,0] ?_ ?_ ![b,c,0,0]
  · change ridge shell 1 3 ≠ 0
    rw [shell_ridge]
    norm_num
  intro i
  have l := h.frame.pair_eq (a i) (d i)
  have j := shell_frame.pair_eq (a i) (d i)
  rw [h.paired] at l
  rw [shell_paired] at j
  simp only [ridge,sub_neg_eq_add,← sub_eq_add_neg (a i) (d i),e] at l j
  linear_combination -l + g (a i - d i) (a i) (-d i) * j

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.shell_paired
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Leader.ridge_even

end
end TasakaFour.EvenRows.Graph.EdgeOrder
