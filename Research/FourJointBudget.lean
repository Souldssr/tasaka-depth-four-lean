import FourJointPrice
import FourJointInitial

/-! # The shared test fits in every remaining weight -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {A B C D m d r k : ℕ}

theorem joint_fit (hn : 48 ≤ n) : jointPrice n + 1 ≤ Fintype.card (Grid n) := by
  rcases lt_or_ge n 144 with h|h
  · exact JointCost.initial hn h
  obtain ⟨v,rfl⟩ : ∃ v, n=v+144 := ⟨n-144,by omega⟩
  nlinarith only [JointCost.upper (show 144≤v+144 by omega),JointCost.lower (v+144),
    Nat.zero_le v,Nat.zero_le (v^2),Nat.zero_le (v^3)]

theorem joint_failure (hn : 48 ≤ n) (bad : ¬TasakaSpec.IsomorphismAt (2*n+12)) :
    ∃ (q : Rows n) (A B C D : ℕ), JointWitness q ∧ Peaks q A B C D ∧ max A B ≤ D := by
  obtain ⟨q,A,B,C,D,w,p⟩ := joint_failure_of_price (joint_fit hn) bad
  exact ⟨q,A,B,C,D,w,p,w.last p⟩

#print axioms TasakaFour.Column.Curvature.joint_fit
#print axioms TasakaFour.Column.Curvature.joint_failure
end
end TasakaFour.Column.Curvature
