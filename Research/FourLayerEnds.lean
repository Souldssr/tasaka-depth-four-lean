import FourFaceEnds

/-! # Consequences for three symmetric maximal faces -/
namespace TasakaFour.Column
noncomputable section
open FaceConditions
variable {n A B C D m l : ℕ} {w : Rows n} {q : Tensor}

theorem FaceConditions.Ends.outer (h : Ends n A m l q)
    (p : FaceConditions n A q) : rest q A 0 l (m+2) ≠ 0 := by
  have v := h.live
  rw [p.part_sym,p.part_shift 0 m] at v
  have a : part q A m (0+1) (l+1) ≠ 0 := by
    intro e
    apply v
    rw [e,zero_div,mul_zero]
  rw [p.rest_upper_end h.high]
  exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr (bin_next_gt m).ne) a)
    (mul_ne_zero (adjacent_ne _) (adjacent_ne _))

theorem FaceConditions.Ends.leading (h : Ends n A m l q)
    (p : FaceConditions n A q) : ∀ i j, rest q A 0 i j ≠ 0 → l ≤ i := by
  intro i j v
  have := h.low.supp _ _ (Or.inl v)
  have : j ≤ m+2 := le_of_not_gt fun t =>
    v (two_cap (m:=m+1) (p.rest_kernel 0) (p.cut h.high 0) _ _ t)
  omega

theorem LastLayer.ends (p : LastLayer w A B C D) (hn : 48 ≤ n)
    (h : ThreeFaces (values w) A D) :
    3*n+2 ≤ 7*D ∧ D=A+1 ∧ ∃ m l, Ends n A m l (values w) ∧ 18 ≤ m+l+2 ∧
      rest (values w) A 0 l (m+2) ≠ 0 ∧
      (∀ i j, rest (values w) A 0 i j ≠ 0 → l ≤ i) := by
  obtain ⟨_,hb,ha⟩ := p.side h.d
  have z := p.conditions h
  have key : ∃ a i j, part (values w) A a i j ≠ 0 := by
    obtain ⟨v,hv,e⟩ := p.second
    exact ⟨v.a,v.c,v.d,by rw [part,ha,← hb,← e,values_at]; exact hv⟩
  have := p.above
  obtain ⟨m,l,e⟩ := z.ends key (by omega)
  have := e.sum
  have := e.gap
  have := e.cap
  exact ⟨by omega,by omega,m,l,e,by omega,e.outer z,e.leading z⟩

#print axioms TasakaFour.Column.FaceConditions.Ends.outer
#print axioms TasakaFour.Column.LastLayer.ends
end
end TasakaFour.Column
