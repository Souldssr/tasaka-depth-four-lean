import FourSplitGaps

/-! # The earliest active row of a split form has two small gaps -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {C D d r a k : ℕ} {g : Slice}

namespace Split
variable (p : Split P)
include p

theorem first_edge (z : ∀ i j k, k ≤ d → P i j k = 0) (i j : ℕ) :
    lowerSum (level P (d+1)) i j = bin (d+1) d * P d (j+1) i := by
  unfold level
  rw [p.commute,lowerSum,sum_range_succ]
  have w : (∑ x ∈ range d, bin (d+1) x * P x (d+1+j-x) i) = 0 := by
    apply sum_eq_zero
    intro x hx
    rw [p.before z x _ _ (mem_range.mp hx),mul_zero]
  simp only [w,zero_add,show d+1+j-d=j+1 by omega]

theorem first_low (z : ∀ i j k, k ≤ d → P i j k = 0)
    (i j : ℕ) (t : j < d) :
    P i j (d+1) = 0 ∧ lowerSum (level P (d+1)) i j = 0 := by
  have a : P d (j+1) i = 0 := by
    rcases (show j+1≤d by omega).eq_or_lt with u|u
    · rw [u]
      exact neg_eq_self.mp (p.skew _ _ _).symm
    rw [p.skew,p.before z _ _ _ u,neg_zero]
  rw [p.skew i j,p.before z j i _ t,neg_zero,p.first_edge z,a,mul_zero]
  exact ⟨rfl,rfl⟩

theorem gaps_bound (z : ∀ i j k, k ≤ d → P i j k = 0)
    (u : capped C P) (v : ∀ i j k, D < k → P i j k = 0) (w : C ≤ D)
    (live : ∃ i j, i+j=r ∧ P i j (d+1) ≠ 0) :
    2*max d (r-C) + 2*max d (r-D) < r := by
  refine gaps (g:=level P (d+1)) (fun i j => p.skew _ _ _) ?_ ?_ live
  · intro i j e h
    rcases lt_or_ge i d with t|t
    · exact p.before z i j _ t
    exact u _ _ _ (Or.inr (by omega))
  intro i j e h
  rcases lt_or_ge j d with t|t
  · exact p.first_low z _ _ t
  refine ⟨u _ _ _ (Or.inl (by omega)),?_⟩
  rw [p.first_edge z,v _ _ _ (by omega),mul_zero]

theorem size (wt : ∀ i j k, P i j k ≠ 0 → i+j+k=s)
    (u : capped C P) (v : ∀ i j k, D < k → P i j k = 0) (w : C ≤ D)
    (live : ∃ i j k, P i j k ≠ 0) :
    ∃ d i j, P i j (d+1) ≠ 0 ∧ i+j+(d+1)=s ∧
      (∀ x y k, k ≤ d → P x y k = 0) ∧
      2*max d (i+j-C) + 2*max d (i+j-D) < i+j := by
  classical
  have h : ∃ k, ∃ i j, P i j k ≠ 0 := by
    obtain ⟨i,j,k,e⟩ := live
    exact ⟨k,i,j,e⟩
  obtain ⟨i,j,t⟩ := Nat.find_spec h
  have l : Nat.find h ≠ 0 := by
    intro e
    exact t (by rw [e,p.at_zero])
  obtain ⟨d,e⟩ := Nat.exists_eq_succ_of_ne_zero l
  rw [e] at t
  have b (x y k : ℕ) (hk : k ≤ d) : P x y k = 0 := by
    by_contra nz
    have := Nat.find_min' h (show ∃ i j, P i j k ≠ 0 from ⟨x,y,nz⟩)
    omega
  exact ⟨d,i,j,t,wt _ _ _ t,b,p.gaps_bound b u v w ⟨i,j,rfl,t⟩⟩

end Split
#print axioms TasakaFour.Column.Curvature.Split.gaps_bound
#print axioms TasakaFour.Column.Curvature.Split.size
end
end TasakaFour.Column.Curvature
