import FourCrownShell

/-! All thirteen factors are necessary, without a degree bound. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

theorem shell_poly : Poly3 shell := by
  intro _ _ _ a b c
  have l := ((((b.mul c).mul (b.sub c)).mul (b.add c)).mul
    (((Poly.cn 2).mul b).sub c)).mul (b.sub ((Poly.cn 2).mul c))
  exact l.mul (((a.mul ((a.pow 2).sub (b.pow 2))).mul
    ((a.pow 2).sub (c.pow 2))).mul ((a.pow 2).sub ((b.sub c).pow 2)))

theorem Frame.factor (h : Frame f) : DivBy f shell := by
  have a := h.triangle_div
  have b := a.addT 0 0 3 1 (fun x y => by
    have e := h.odd 0 x y
    rw [neg_zero] at e
    rw [zero_mul,zero_mul,zero_add]
    linear_combination e/2) (by norm_num [disc])
  have c := b.addT 1 0 3 1 (fun x y => by
    rw [one_mul,zero_mul,add_zero,h.edge]) (by norm_num [disc])
  have d := c.addT (-1) 0 3 1 (fun x y => by
    rw [neg_one_mul,zero_mul,add_zero,h.odd,h.edge,neg_zero]) (by norm_num [disc])
  have e := d.addT 0 1 3 1 (fun x y => by
    rw [zero_mul,one_mul,zero_add,h.anti,h.edge,neg_zero]) (by norm_num [disc])
  have i := e.addT 0 (-1) 3 1 (fun x y => by
    rw [zero_mul,neg_one_mul,zero_add,h.odd,h.anti,h.edge,neg_zero,neg_zero]) (by norm_num [disc])
  have j := i.addT 1 (-1) 3 1 (fun x y => by
    rw [one_mul,neg_one_mul,← sub_eq_add_neg,h.diff]) (by norm_num [disc])
  have k := j.addT (-1) 1 3 1 (fun x y => by
    rw [neg_one_mul,one_mul,show -x+y=-(x-y) by ring,h.odd,h.diff,neg_zero])
    (by norm_num [disc])
  obtain ⟨q,pq,r⟩ := k.quot
  refine ⟨shell_poly,q,pq,fun t x y => ?_⟩
  rw [r,shell,fence]
  ring

theorem shell_frame : Frame shell := by
  refine ⟨shell_poly,?_,?_,?_,?_,?_⟩
  · intro t x y
    rw [shell,shell,fence,fence,neg_sq]; ring
  · intro t x y
    rw [shell,shell,show disc (-x) (-y) = disc x y by unfold disc; ring,
      show fence t (-x) (-y) = fence t x y by unfold fence; ring]
  · intro t x y
    rw [shell,shell,show disc y x = -disc x y by unfold disc; ring,
      show fence t y x = fence t x y by unfold fence; ring,neg_mul]
  · intro t x y
    rw [shell,shell,show disc x (x-y) = -disc x y by unfold disc; ring,
      show fence t x (x-y) = fence t x y by unfold fence; ring,neg_mul]
  intro x y
  simp only [shell,fence,sub_self,mul_zero,zero_mul]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Frame.factor
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.shell_frame

end
end TasakaFour.EvenRows.Graph.EdgeOrder
