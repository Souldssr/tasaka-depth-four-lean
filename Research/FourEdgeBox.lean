import FourEdgeStep

/-! # Vanishing in a box from sparse conditions on its edges -/
namespace TasakaFour.Column
noncomputable section
variable {n m p : ℕ} {q : Tensor}

/-- At this cutoff a nonzero word would contain exactly one small
index. In particular, no index belongs to the middle interval. -/
theorem edge_gap (he : Equation n q) (hb : Box n m q) (hn : n+p=3*m)
    (h : Above q (m+p)) : Avoids q (2*p) (m-2*p-1) := by
  intro k hk hl a b c d hp
  by_contra ne
  obtain ⟨ht,u,v,w,y,hb'⟩ := limits he h hb a b c d ne
  let i := min (min a b) (min c d)
  have := hb' i (by unfold i; omega) (by unfold i; omega) (by unfold i; omega)
    (by unfold i; omega)
  unfold i at this
  omega

theorem edge_zero (he : Equation n q) (hb : Box n m q) (hn : n+p=3*m)
    (hz : ∀ a b c, q a b c 0 = 0) (hp : 7*p+1 ≤ m) (pos : 0 < p) (edge : SparseEdge q m) :
    ∀ a b c d, q a b c d = 0 := by
  have h := edge_above he hb hn hz (by omega) edge
  have g := edge_gap he hb hn h
  apply gap_zero he (by omega : 2*(2*p)+1 ≤ m-2*p-1) g
  · exact ⟨fun a b c d _ => h.left a b c d (by omega),fun a b c d _ =>
      h.mid a b c d (by omega),fun a b c d _ => h.right a b c d (by omega)⟩
  · intro a b c d ne
    have := hb a b c d ne
    omega

theorem boxed {w : Rows n}
    (hw : ∀ v, w v ≠ 0 → v.a ≤ m ∧ v.b ≤ m ∧ v.c ≤ m ∧ v.d ≤ m) :
    Box n m (values w) := by
  intro a b c d h
  unfold values at h
  split at h
  next ht => exact ⟨ht,hw ⟨a,b,c,d,ht⟩ h⟩
  next => exact (h rfl).elim

theorem one_below {w : Rows n} (hz : Vanishes (Z n) w)
    (hw : ∀ v, w v ≠ 0 → v.a ≤ m ∧ v.b ≤ m ∧ v.c ≤ m ∧ v.d ≤ m)
    (hm : 8 ≤ m) (hn : 3*m ≤ n+1) : w = 0 := by
  by_cases h : 3*m ≤ n
  · exact bounded_zero hz hw h
  have hb := boxed hw
  have hzero := edge_zero (p := 1) (equation_of_column hz) hb (by omega)
    (end_zero hz) (by omega) (by decide) (sparse_near hb hn)
  funext v
  exact (values_at w v).symm.trans (hzero _ _ _ _)

#print axioms TasakaFour.Column.edge_zero
#print axioms TasakaFour.Column.one_below
end
end TasakaFour.Column
