import FourSidePeak

/-! # Symmetry of the highest defect and the skew commutator slice -/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
variable {A B C D : ℕ}

namespace SidePeak
variable (p : SidePeak q A B C D m)
include p

theorem panel_zero (small : m+1<D)
    (e : ∀ i j, sideRow q D m i j = sideRow q D m j i) :
    ∀ i j, sidePanel q D m i j = 0 := by
  let f := sidePanel q D m
  have sk : ∀ a b, f a b = -f b a := fun a b => comm_skew q D a b (m+1)
  have scale (i j : ℕ) : bin (i+1) i * lowerSum f (j+1) i =
      bin (j+1) j * lowerSum f (i+1) j := by
    have h := e (i+1) (j+1)
    rw [p.side_formula,p.side_formula,p.high_sym j i] at h
    unfold f
    linear_combination h
  intro i j
  by_contra ne
  obtain ⟨x,y,u,a,b⟩ := quarter_detect (f:=f) (r:=i+j) sk scale ⟨i,j,rfl,ne⟩
  have w := comm_wt q D x y (m+1) b
  have h : y ≤ m+2 := le_of_not_gt (fun g => b (p.commBound _ _ _ (Or.inr g)))
  exact b (stamp_zero (f:=f) sk scale
    (p.tested (i+j) (m+1) (by omega) (by omega) (by omega) small) x y u)

theorem row_base (b : ℕ) : sideRow q D m 0 b = 0 := by
  simp only [sideRow,two,jump,topPair,end_zero p.hz,range_zero,sum_empty,add_zero]

theorem row_end (a : ℕ) : sideRow q D m a 0 = 0 := by
  cases a with
  | zero => exact p.row_base _
  | succ a => rw [p.row_eq,sideDiff,third,third,end_zero p.hz,end_zero p.hz,sub_zero,mul_zero]

theorem panel_formula (z : ∀ i j, sidePanel q D m i j = 0) (i j : ℕ) :
    sideRow q D m (i+1) (j+1) =
      -(bin (i+1) i * bin (j+1) j * sideHigh q D m j i) := by
  rw [p.side_formula]
  simp only [lowerSum,z,mul_zero,sum_const_zero]
  ring

theorem panel_iff (small : m+1<D) :
    (∀ i j, sidePanel q D m i j = 0) ↔
    (∀ i j, sideRow q D m i j = sideRow q D m j i) := by
  refine ⟨?_,p.panel_zero small⟩
  intro z i j
  cases i with
  | zero => rw [p.row_base,p.row_end]
  | succ i =>
    cases j with
    | zero => rw [p.row_end,p.row_base]
    | succ j => rw [p.panel_formula z,p.panel_formula z,p.high_sym j i]; ring

theorem tight (z : ∀ i j, sidePanel q D m i j = 0) :
    n ≤ D+3*m+2 ∧ ∃ i j, i ≤ m ∧ j ≤ m ∧ sideHigh q D m i j ≠ 0 := by
  obtain ⟨i,b,hi,hb,wt,ne⟩ := p.active
  obtain ⟨j,rfl⟩ : ∃ j, b=j+1 := Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [p.panel_formula z] at ne
  have h : sideHigh q D m j i ≠ 0 := fun h => ne (by rw [h,mul_zero,neg_zero])
  have b : j ≤ m+2 := le_of_not_gt fun l => h (p.commBound _ _ _ (Or.inl l))
  have c : j ≠ m+2 := by
    intro a
    rw [a] at h
    exact h (neg_eq_self.mp (comm_skew q D (m+2) (m+2) i).symm)
  have d : j ≠ m+1 := fun a => h (by rw [a,p.high_sym,high_end,z])
  exact ⟨by omega,j,i,by omega,hi,h⟩

theorem row_nonsymm (small : m+1<D) (h : capped (m+1) (commFace q D)) :
    ¬ (∀ i j, sideRow q D m i j = sideRow q D m j i) := by
  intro e
  obtain ⟨_,i,j,_,_,ne⟩ := p.tight (p.panel_zero small e)
  exact ne (h _ _ _ (by omega))

end SidePeak

#print axioms TasakaFour.Column.Recovery.SidePeak.panel_iff
#print axioms TasakaFour.Column.Recovery.SidePeak.tight
#print axioms TasakaFour.Column.Recovery.SidePeak.row_nonsymm


end
end TasakaFour.Column.Recovery
