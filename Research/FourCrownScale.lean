import FourCrownSymmetry

/-! The residual equation commutes with scaling. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

def zoom (g : Tri) (u : ℂ) : Tri := fun t x y => g (u*t) (u*x) (u*y)

theorem Invariant.zoomed (h : Invariant g) (u : ℂ) : Invariant (zoom g u) := by
  refine ⟨fun _ _ _ a b c => h.poly _ _ _ ((Poly.cn u).mul a)
    ((Poly.cn u).mul b) ((Poly.cn u).mul c),?_,?_,?_,?_⟩
  · intro t x y; rw [zoom,zoom,mul_neg,h.even]
  · intro t x y; rw [zoom,zoom,mul_neg,mul_neg,h.flip]
  · intro t x y; exact h.sym _ _ _
  intro t x y; rw [zoom,zoom,mul_sub,h.mirror]

theorem shell_scale (u t x y : ℂ) : shell (u*t) (u*x) (u*y) = u^13 * shell t x y := by
  have a : disc (u*x) (u*y) = u^6 * disc x y := by unfold disc; ring
  have b : fence (u*t) (u*x) (u*y) = u^7 * fence t x y := by unfold fence; ring
  rw [shell,a,b,shell]; ring

theorem lead_scale (g : Tri) (u b c p x y : ℂ) :
    lead (dress g) (u*b) (u*c) (u*p) (u*x) (u*y) =
    u^14 * lead (dress (zoom g u)) b c p x y := by
  have j (t : ℂ) : around (dress g) (u*t) (u*p) (u*x) (u*y) =
      u^13 * around (dress (zoom g u)) t p x y := by
    simp only [around,dress,zoom,← mul_neg,← mul_sub,← mul_add,shell_scale]
    ring
  rw [lead,lead,← mul_add,← mul_sub,j,j]
  ring

theorem Residue.zoomed (h : Residue g) (u : ℂ) (hu : u ≠ 0) : Residue (zoom g u) := by
  refine ⟨h.toInvariant.zoomed u,fun b c d => ?_⟩
  have z := h.sum (u*b) (u*c) (u*d)
  have L (r s x y t : ℂ) :=
    lead_scale g u r s x y t
  have i (r x y : ℂ) := L r 0 0 x y
  have j (r p x y : ℂ) := L r 0 p x y
  have k (r s x y : ℂ) := L r s 0 x y
  simp only [mul_zero] at i j k
  simp only [balance,i,j,k] at z
  apply mul_left_cancel₀ (pow_ne_zero 14 hu)
  rw [mul_zero,balance]
  linear_combination z

set_option maxHeartbeats 1500000 in
theorem Residue.sample_eq (h : Residue g) :
    27*g 2 4 (-1) + 5*g 2 3 (-1) = 16*g 1 3 (-2) := by
  have z := h.sum 1 2 3
  norm_num [balance,lead,around,dress,shell,disc,fence,h.even] at z
  have e (t x y : ℂ) : g t x (-y) = g t y (-x) := by
    rw [h.sym t (-y),← h.flip t _ _,neg_neg]
  have m := h.mirror 2 3 4
  norm_num at m
  rw [e 1 2 3,e 2 1 3,e 2 1 4,← m] at z
  linear_combination z / 90720

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Residue.zoomed
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Residue.sample_eq

end
end TasakaFour.EvenRows.Graph.EdgeOrder
