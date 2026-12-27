import FourSeparatedLast

/-! # Exclusion of a separated last maximum for a grid witness -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {A B C D : ℕ}

theorem strip_point (g : strip f) (h : 12 ≤ D) (t : ℕ) :
    ∃ i j k, i+j+k=t ∧ bracket f i D j k = 0 := by
  by_cases t3 : t=3
  · exact ⟨1,1,1,by omega,g 1 D 1 1 (by rw [period_formula]; omega) le_rfl (by decide)⟩
  refine ⟨0,t/2,t-t/2,by omega,g _ _ _ _ (by rw [period_formula]; omega) (by omega) ?_⟩
  unfold width
  split <;> omega

namespace Witness
variable (u : Witness q) (p : Peaks q A B C D)
include u p

theorem no_separation (hn : 48 ≤ n) : D ≤ max (max A B) C + 1 := by
  let m := max (max A B) C
  have c : FrontBound m (values q) := by
    intro i j k d ne
    have := p.val _ _ _ _ ne
    unfold m
    omega
  by_contra bad
  obtain ⟨v,ne,vd⟩ := p.last
  have sm := v.total
  have top := p.top v ne
  have big : 12 ≤ D := by unfold m at *; omega
  obtain ⟨i,j,k,t,z⟩ := strip_point u.grid big (n-D)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
  have a (x y z : ℕ) : values q x y z (d+1) = values q (x+y+z) 0 0 (d+1) :=
    c.constant u.sym (equation_of_column u.eqn) (unbounded_box q) (by unfold m; omega)
      (fun _ _ _ _ h => (p.val _ _ _ _ h).2.2.2) x y z
  change v.d=d+1 at vd
  change bracket (values q) i (d+1) j k = 0 at z
  rw [c.value _ _ _ _ (by unfold m; omega),a] at z
  exact ne (by rw [← values_at q v,vd,a,show v.a+v.b+v.c=k+j+i by omega,z])

theorem near (hn : 48 ≤ n) : D ≤ A+2 ∨ (A+3 ≤ D ∧ D ≤ C+1) := by
  have v := u.no_separation p hn
  have := p.caps u.eqn
  omega

end Witness

theorem near_failure (hn : 48 ≤ n) (bad : ¬TasakaSpec.IsomorphismAt (2*n+12)) :
    ∃ (q : Rows n) (A B C D : ℕ), Witness q ∧ Peaks q A B C D ∧
      (D ≤ A+2 ∨ (A+3 ≤ D ∧ D ≤ C+1)) := by
  obtain ⟨q,u⟩ := grid_failure bad
  obtain ⟨a,b,c,d,p⟩ := has_peaks (q:=q) (fun h => u.live (by
    intro i j k t
    simp [h,bracket,frontComm,backComm,values]))
  exact ⟨q,a,b,c,d,u,p,u.near p hn⟩

#print axioms TasakaFour.Column.Curvature.Witness.no_separation
#print axioms TasakaFour.Column.Curvature.near_failure
end
end TasakaFour.Column.Curvature
