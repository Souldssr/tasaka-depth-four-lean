import FourCrownBound
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! An estimate on the whole disk, separating scale from direction. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

open Metric

def central (g : Tri) (u : ℂ) := g (2*u) (4*u) (-u)

theorem Residue.peak (h : Residue g) (v : ℂ) :
    ∃ u : ℂ, ‖u‖ ≤ ‖v‖ ∧ ∀ w : ℂ, ‖w‖ ≤ ‖v‖ → ‖central g w‖ ≤ ‖central g u‖ := by
  obtain ⟨p,hp⟩ := affine_ray h.poly 2 4 (-1)
  have e : central g = fun x => p.eval x := by
    funext z
    simpa only [central,mul_neg,mul_one,mul_comm z,neg_one_mul] using hp z
  have c : Continuous (fun w => ‖central g w‖) := by
    rw [e]; exact p.continuous.norm
  obtain ⟨u,hu,um⟩ := (isCompact_closedBall (0:ℂ) ‖v‖).exists_isMaxOn
    (nonempty_closedBall.mpr (norm_nonneg v)) c.continuousOn
  refine ⟨u,by simpa only [mem_closedBall,dist_zero_right] using hu,?_⟩
  intro w hw
  exact um (a:=w) (by simpa only [mem_closedBall,dist_zero_right] using hw)

def energy (t x y : ℂ) := t^2 + x^2 + y^2 + (x-y)^2

theorem central_energy (v : ℂ) : energy (2*v) (4*v) (-v) = 46*v^2 := by
  unfold energy; ring

theorem energy_match (a b c : ℂ) :
    ∃ w : ℂ, energy a b c = 46*w^2 ∧ ‖energy a b c‖ = 46*‖w‖^2 := by
  obtain ⟨w,r⟩ := IsAlgClosed.exists_pow_nat_eq (energy a b c / 46) (by decide : 0 < 2)
  have t : energy a b c = 46*w^2 := by rw [r]; ring
  refine ⟨w,t,?_⟩
  rw [t,norm_mul,norm_pow]; norm_num

/-- Only directions with the indicated quadratic value need to be compared. -/
def Variation (g : Tri) (R D : ℝ) : Prop :=
  ∀ u : ℂ, ‖u‖ ≤ R → ∀ w : ℂ,
    (39*u^2 = 46*w^2 → ‖g u (3*u) (-2*u) - central g w‖ ≤ D) ∧
    (30*u^2 = 46*w^2 → ‖g (2*u) (3*u) (-u) - central g w‖ ≤ D)

theorem Residue.disk (h : Residue g) (v : ℂ) {D : ℝ} (r : Variation g ‖v‖ D) :
    ‖central g v‖ ≤ 7/2 * D := by
  obtain ⟨u,hu,hm⟩ := h.peak v
  have c (t x y : ℂ) (he : ‖energy t x y‖ ≤ 46 * ‖u‖^2)
      (e : ∀ w : ℂ, energy t x y = 46*w^2 → ‖g t x y - central g w‖ ≤ D) :
      ‖g t x y‖ ≤ D + ‖central g u‖ := by
    obtain ⟨w,j,k⟩ := energy_match t x y
    have l : ‖w‖ ≤ ‖u‖ := by nlinarith [norm_nonneg u,norm_nonneg w]
    exact (norm_le_norm_sub_add (g t x y) (central g w)).trans
      (add_le_add (e w j) (hm w (l.trans hu)))
  have a : energy u (3*u) (-2*u) = 39*u^2 := by unfold energy; ring
  have b : energy (2*u) (3*u) (-u) = 30*u^2 := by unfold energy; ring
  have i := c u (3*u) (-2*u) (by
    rw [a,norm_mul,norm_pow]
    norm_num
    nlinarith [sq_nonneg ‖u‖]) (fun w z => (r u hu w).1 (a.symm.trans z))
  have j := c (2*u) (3*u) (-u) (by
    rw [b,norm_mul,norm_pow]
    norm_num
    nlinarith [sq_nonneg ‖u‖]) (fun w z => (r u hu w).2 (b.symm.trans z))
  apply (hm v le_rfl).trans
  have z := h.contract u
  change ‖central g u‖ ≤ _ at z
  linarith only [z,max_le i j]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Residue.disk

end
end TasakaFour.EvenRows.Graph.EdgeOrder
