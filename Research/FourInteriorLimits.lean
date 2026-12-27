import FourInteriorPeak

/-! # Locating a nonzero internal term and its two different periods -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {A B C D m d r k : ℕ}
namespace Hollow
variable (p : Hollow s P)
include p

theorem extreme (z : ∀ i j k, i<m → P i j k = 0)
    (live : ∃ i j k, P i j k ≠ 0) :
    ∃ h, (∀ i j k, h < k → P i j k = 0) ∧
      2*m≤h ∧ s≤4*h ∧ h+4*m < s ∧
      (∃ i j, i+j+h=s ∧ 3*i < j ∧ P i j h ≠ 0) ∧
      (∃ i j, wedge (level P h) i j ≠ 0) ∧
      ∀ x y, bin (x+1) x * lowerSum (level P h) (y+1) x =
        bin (y+1) y * lowerSum (level P h) (x+1) y := by
  classical
  obtain ⟨a,b,k,ne⟩ := live
  obtain ⟨x,y,u,mu,_,hu⟩ := p.sixfold z _ _ _ ne
  let S := (range (s+1)).filter fun t => ∃ i j, P i j t ≠ 0
  have mem (i j t : ℕ) (v : P i j t ≠ 0) : t ∈ S :=
    mem_filter.mpr ⟨mem_range.mpr (by have := p.wt _ _ _ v; omega),i,j,v⟩
  have e : S.Nonempty := ⟨u,mem _ _ _ hu⟩
  obtain ⟨_,i,j,hij⟩ := mem_filter.mp (max'_mem S e)
  have high := le_max' S u (mem _ _ _ hu)
  have zero (i j t : ℕ) (ht : S.max' e < t) : P i j t = 0 := by
    by_contra hn
    exact (not_le_of_gt ht) (le_max' S t (mem _ _ _ hn))
  generalize S.max' e = h at high hij zero
  cases h with
  | zero => exact (hij (p.axes _ _ _ (Or.inr (Or.inr rfl)))).elim
  | succ h =>
    have per := peak_period p.toJacobi p.curve zero
    have w := p.wt _ _ _ hij
    have t := p.width z _ _ _ hij
    refine ⟨h+1,zero,by omega,p.last_bound zero i j hij,by omega,?_,?_,per⟩
    · obtain ⟨c,d,v,bnd,nz⟩ := quarter_detect (f:=level P (h+1)) (r:=i+j)
        (fun _ _ => p.swap _ _ _) per ⟨i,j,rfl,hij⟩
      exact ⟨c,d,by omega,by omega,nz⟩
    by_contra! bad
    exact hij (peak_distinct p.toJacobi p.curve zero bad i j)

end Hollow

theorem Node.last_change (p : Node P) (wt : ∀ i j k, P i j k ≠ 0 → i+j+k=s)
    (z : ∀ i j k, m < k → changeRow P i j k = 0) :
    ∀ i j k, m < k → P i j k = 0 := by
  have step (t : ℕ) (u : ∀ i j k, t < k → P i j k = 0) :
      ∀ i j k, m < k → P i j k = 0 := by
    induction t with
    | zero => exact fun i j k h => u i j k (by omega)
    | succ t ih =>
      by_cases b : t < m
      · exact fun i j k h => u i j k (by omega)
      have e : level P (t+1) = level (shear P) (t+1) := by
        funext i j
        exact (sub_eq_zero.mp (z i j (t+1) (by omega))).symm
      have a (x y : ℕ) : wedge (level P (t+1)) x y = 0 := by rw [e,p.period]
      apply ih
      intro i j k h
      by_cases kt : t+1=k
      · subst k
        exact peak_distinct p.toJacobi p.curve u a i j
      exact u _ _ _ (by omega)
  apply step s
  intro i j k h
  by_contra ne
  have := wt i j k ne
  omega

#print axioms TasakaFour.Column.Curvature.Hollow.extreme
#print axioms TasakaFour.Column.Curvature.Node.last_change
end
end TasakaFour.Column.Curvature
