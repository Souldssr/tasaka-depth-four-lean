import FourCrownPair

/-! The six-term equation includes the paired test and excludes the minimal factor. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

theorem Frame.repeat (h : Frame f) (t p x : ℂ) : around f t p x x = 0 := by
  have e : f t (x+p) (-x+p) = -f t (x-p) (-x-p) := by
    rw [show x+p = -(-x-p) by ring,show -x+p = -(x-p) by ring,h.flip,h.anti]
  unfold around
  rw [h.diagonal,h.diagonal,e]
  ring

theorem Frame.corner (h : Frame f) (b c : ℂ) : lead f c 0 0 b c = 0 := by
  have e : f c b (-c) = 0 := by
    rw [← h.flip,neg_neg,h.anti,h.edge,neg_zero]
  have r : f c b c = 0 := by rw [h.anti,h.edge,neg_zero]
  simp [lead,around,r,e]

theorem Frame.balance_pair (h : Frame f) (b c : ℂ) :
    balance (lead f) b c c = lead f b c 0 b c := by
  have t (x y p z : ℂ) : lead f x y p z z = 0 := by
    simp [lead,h.repeat]
  simp only [balance,t,h.corner,add_zero,sub_zero,zero_add]

theorem leader_iff (f : Tri) :
    Leader f ↔ Frame f ∧ ∀ b c d, balance (lead f) b c d = 0 := by
  refine ⟨fun h => ⟨h.frame,h.sum⟩,?_⟩
  rintro ⟨h,s⟩
  exact ⟨h.poly,h.odd,h.flip,h.anti,h.mirror,h.edge,s,
    fun b c => (h.balance_pair b c).symm.trans (s b c c)⟩

set_option maxHeartbeats 800000 in
theorem shell_balance : balance (lead shell) 1 2 3 = 1451520 := by
  norm_num [balance,lead,around,shell,disc,fence]

theorem shell_obstruction :
    Frame shell ∧ (∀ b c, lead shell b c 0 b c = 0) ∧ ¬Leader shell := by
  refine ⟨shell_frame,shell_paired,fun h => ?_⟩
  have e := h.sum 1 2 3
  rw [shell_balance] at e
  norm_num at e

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.leader_iff
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.shell_balance
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.shell_obstruction

end
end TasakaFour.EvenRows.Graph.EdgeOrder
