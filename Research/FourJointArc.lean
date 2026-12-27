import FourJointWindow

/-! The paired equation controls a continuum of directions relative to
the very same maximum as the isolated, coupled directions. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

namespace Network
variable {k : ℕ} (p : Grade k g) (h : Residue g)
include p

open Drift
include h

theorem ridge_move (s : ℂ) : g 1 (1-2*s) (-s) = g (1-2*s) (1-s) (-s) := by
  have d := h.ridge (1-s) s
  rw [sub_add_cancel,show 1-s-s = 1-2*s by ring] at d
  rw [← d]
  apply equal p <;> ring

def ArcSmall (g : Tri) (M : ℝ) : Prop :=
  ∀ s : ℝ, 1/4 ≤ s → s ≤ 1/2 → ‖g 1 (1-2*s) (-s)‖ < M/10000

theorem arc (l : 18 ≤ k) {M : ℝ} (z : Maximum g M) : ArcSmall g M := by
  intro s lo hi
  rw [ridge_move p h]
  have e := shrink (show Scale (2*k) g from p.scale) z.2.1 (by norm_num : (0:ℝ) < 3/4)
    (1-2*s) (1-s) (-s) (abs_le.mpr (by constructor <;> linarith))
    (abs_le.mpr (by constructor <;> linarith)) (abs_le.mpr (by constructor <;> linarith))
  push_cast at e
  have q : (3/4:ℝ)^(2*k) < 1/10000 := by
    apply lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by omega : 36 ≤ 2*k))
    norm_num
  linarith only [e,mul_lt_mul_of_pos_right q z.1]

theorem joint (l : 18 ≤ k) (ne : g ≠ 0) :
    ∃ M, Maximum g M ∧ JointSmall g M ∧ ArcSmall g M := by
  obtain ⟨M,z⟩ := cube_max (show Scale (2*k) g from p.scale) p.poly ne
  exact ⟨M,z,simultaneous p h l z,arc p h l z⟩

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Network.ridge_move
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Network.arc
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Network.joint
end Network
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
