import FourClosedMeter

/-! # The grid is also an unconditional lower bound on the solution dimension -/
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
open LinearMap

theorem meter_bound {l : Readings n →ₗ[ℚ] (Reserve n → ℚ)}
    (h : Function.Injective l) :
    finrank ℚ (ker (meter l)) ≤ finrank ℚ (pureSpace n) := by
  let f : ker (meter l) →ₗ[ℚ] pureSpace n :=
    { toFun := fun u => ⟨u.val.1.val,(meter_parts l h (mem_ker.mp u.property)).1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have i : Function.Injective f := by
    intro u v e
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun p => p.val) e)
    exact (meter_parts l h (mem_ker.mp u.property)).2.trans
      (meter_parts l h (mem_ker.mp v.property)).2.symm
  exact finrank_le_finrank_of_injective i

theorem closed_balance (n : ℕ) :
    finrank ℚ (ker (Z n).mulVecLin) + Fintype.card (Grid n) ≤
    countOOS n + finrank ℚ (closedSpace n) := by
  obtain ⟨l,h⟩ := pack_exists n
  have e := finrank_range_add_finrank_ker (meter l)
  have r : finrank ℚ (range (meter l)) ≤ finrank ℚ (Ordered n → ℚ) :=
    Submodule.finrank_le _
  rw [finrank_pi,card_ordered] at r
  have w := meter_bound h
  rw [closed_dim]
  unfold KernelGrid at e
  rw [finrank_prod,finrank_pi] at e
  exact e.symm.le.trans (Nat.add_le_add r w)

theorem closed_lower (n : ℕ) :
    Fintype.card (Grid n) ≤ finrank ℚ (closedSpace n) := by
  have h := closed_balance n
  have t := upper_bound n
  rw [Matrix.rank] at t
  have r := finrank_range_add_finrank_ker (Z n).mulVecLin
  rw [finrank_pi,card_Quad] at r
  omega

theorem closed_sufficient
    (h : finrank ℚ (closedSpace n) ≤ Fintype.card (Grid n)) :
    TasakaSpec.IsomorphismAt (2*n+12) := by
  apply (isomorphism_iff_rank n).mpr
  have g := closed_balance n
  have t := upper_bound n
  have r := finrank_range_add_finrank_ker (Z n).mulVecLin
  rw [finrank_pi,card_Quad] at r
  rw [Matrix.rank] at t ⊢
  omega

#print axioms TasakaFour.Column.Curvature.closed_balance
#print axioms TasakaFour.Column.Curvature.closed_lower
#print axioms TasakaFour.Column.Curvature.closed_sufficient
end
end TasakaFour.Column.Curvature
