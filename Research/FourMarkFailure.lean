import FourMarkRead

/-! # A single choice of readings for strict and tied maxima -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {A B C D m : ℕ}

def threePoint (n : ℕ) : Rows n →ₗ[ℚ] ℚ where
  toFun q := marked (values q) (n-3) 0 3 0
  map_add' q v := by simp only [marked,backComm,values_add]; ring
  map_smul' a q := by simp only [marked,backComm,values_smul,RingHom.id_apply,smul_eq_mul]; ring

structure MarkWitness (q : Rows n) : Prop extends MarkRead q where
  zero : project n q = 0
  three : marked (values q) (n-3) 0 3 0 = 0
  live : ¬ LieZero (values q)

theorem mark_pack (hn : 48≤n) :
    ∃ l : ((Tests 3 n × Tests 9 n) × ℚ × ℚ) →ₗ[ℚ] (Grid n → ℚ), Function.Injective l := by
  apply finrank_le_iff_exists_linearMap.mp
  rw [finrank_prod,finrank_prod,finrank_prod,tests_dim,tests_dim,finrank_self,finrank_pi]
  exact marked_fit hn

theorem mark_failure (hn : 48 ≤ n) (bad : ¬TasakaSpec.IsomorphismAt (2*n+12)) :
    ∃ (q : Rows n) (A B C D : ℕ), MarkWitness q ∧ Peaks q A B C D := by
  by_contra! h
  apply bad
  obtain ⟨l,hl⟩ := mark_pack hn
  apply grid_sufficient (l.comp (((observeFace n).prod (observeTop n)).prod
    ((edgePoint n).prod (threePoint n))))
  intro q hz sym p z
  have pair : ((observeFace n q,observeTop n q),edgePoint n q,threePoint n q) = ((0,0),0,0) :=
    hl (z.trans (map_zero l).symm)
  have e : (observeFace n q,observeTop n q) = (0,0) := congrArg Prod.fst pair
  have s : (edgePoint n q,threePoint n q) = (0,0) := congrArg Prod.snd pair
  have extra := edge_zero (show edgePoint n q = 0 from congrArg Prod.fst s)
  have u := observeFace_zero (show observeFace n q = 0 from congrArg Prod.fst e)
  have v := observeTop_zero (show observeTop n q = 0 from congrArg Prod.snd e)
  by_contra live
  obtain ⟨a,b,c,d,t⟩ := has_peaks (q:=q) (fun w => live (by
    intro i j k r
    simp [w,bracket,frontComm,backComm,values]))
  exact h q a b c d ⟨⟨hz,sym,u,v,extra⟩,p,congrArg Prod.snd s,live⟩ t

theorem MarkWitness.strict (w : MarkWitness q) (p : Peaks q A B C D) (h : D < max A B) :
    A=B ∧ A+4 ≤ n ∧ ∃ U : Triple.Form, Hollow (n-A) U ∧ ∃ i j k, U i j k ≠ 0 := by
  refine ⟨(strict_head p w.eqn w.sym h).1,?_⟩
  rcases strict_alternatives p w.eqn w.sym h with ⟨s,v⟩|v
  · have a := w.three
    rw [show n-3=A by omega] at a
    exact (v a).elim
  exact v

#print axioms TasakaFour.Column.Curvature.marked_fit
#print axioms TasakaFour.Column.Curvature.mark_pack
#print axioms TasakaFour.Column.Curvature.mark_failure
#print axioms TasakaFour.Column.Curvature.MarkWitness.strict
end
end TasakaFour.Column.Curvature
