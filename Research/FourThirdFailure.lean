import FourThirdBudget

/-! # The double bracket and the two period tests on a single vector -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {A B C D k m r : ℕ}

def edgePoint (n : ℕ) : Rows n →ₗ[ℚ] ℚ where
  toFun q := values q 0 0 ((n-3)/2) ((n-3)/2+3)
  map_add' _ _ := values_add _ _ _ _ _ _
  map_smul' _ _ := values_smul _ _ _ _ _ _

theorem edge_zero (z : edgePoint n q = 0) : EdgeRead q := by
  intro k e
  change values q 0 0 ((n-3)/2) ((n-3)/2+3) = 0 at z
  rwa [show (n-3)/2=k by omega] at z

structure ThirdWitness (q : Rows n) : Prop where
  eqn : Vanishes (Z n) q
  sym : PairZero (values q)
  zero : project n q = 0
  third : ThirdRead q
  upper : UpperRead q
  edge : EdgeRead q
  live : ¬ LieZero (values q)

theorem third_failure (hn : 48 ≤ n) (bad : ¬TasakaSpec.IsomorphismAt (2*n+12)) :
    ∃ (q : Rows n) (A B C D : ℕ), ThirdWitness q ∧ Peaks q A B C D ∧ D ≤ A+3 := by
  by_contra! h
  apply bad
  obtain ⟨l,hl⟩ := tests_pack hn
  apply grid_sufficient (l.comp (((observe n).prod (observeTop n)).prod (edgePoint n)))
  intro q hz sym p z
  have pair : ((observe n q,observeTop n q),edgePoint n q) = ((0,0),0) :=
    hl (z.trans (map_zero l).symm)
  have e : (observe n q,observeTop n q) = (0,0) := congrArg Prod.fst pair
  have extra := edge_zero (show edgePoint n q = 0 from congrArg Prod.snd pair)
  have u := observe_zero (show observe n q = 0 from congrArg Prod.fst e)
  have v := observeTop_zero (show observeTop n q = 0 from congrArg Prod.snd e)
  by_contra live
  obtain ⟨a,b,c,d,t⟩ := has_peaks (q:=q) (fun w => live (by
    intro i j k r
    simp [w,bracket,frontComm,backComm,values]))
  exact (h q a b c d ⟨hz,sym,p,u,v,extra,live⟩ t).not_ge (third_near hz sym t u v extra)

#print axioms TasakaFour.Column.Curvature.third_failure
end
end TasakaFour.Column.Curvature
