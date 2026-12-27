import FourJointRegion
import FourCrownTwentyTwo
import FourJointTwentyFour
import FourJointTwentySix
import FourJointTwentyEight
import FourJointThirty
import FourJointThirtyTwo
import FourJointThirtyFour
import FourJointThirtySix
import FourJointThirtyEight
import FourJointForty

/-! Transfer of the contraction restrictions and the new exact degree
range to the two tests for the original matrix conjecture. -/
namespace TasakaFour.EvenRows.Graph
noncomputable section
open Finset BrownThree Slots
variable {n : ℕ} {v : Rows n}

open EdgeOrder EdgeOrder.Probe

theorem noResidue_twenty {k : ℕ} (l : k ≤ 20) : NoResidue k := by
  by_cases e : k ≤ 10
  · exact noResidue_ten e
  have u : 11 ≤ k := by omega
  intro g b h
  interval_cases k
  · exact D11.kill b h
  · exact D12.kill b h
  · exact D13.kill b h
  · exact D14.kill b h
  · exact D15.kill b h
  · exact D16.kill b h
  · exact D17.kill b h
  · exact D18.kill b h
  · exact D19.kill b h
  · exact D20.kill b h

theorem parts_through_forty {g : Tri} (h : Residue g) {k : ℕ} (l : k ≤ 20) :
    part (2*k) g = 0 := noResidue_twenty l _ (part_grade h _) (part_residue h _)

theorem order_forty_two {g : Tri} (h : Residue g) {d : ℕ} (l : d < 42) :
    part d g = 0 := by
  rcases Nat.even_or_odd d with ⟨j,rfl⟩|o
  · rw [← two_mul]
    exact parts_through_forty h (by omega)
  funext t x y
  have e := part_scale h.poly d (-1) t x y
  have v := part_inv h.toInvariant d
  rw [neg_one_mul,neg_one_mul,neg_one_mul,v.even,v.flip,o.neg_one_pow,neg_one_mul] at e
  change part d g t x y = 0
  linear_combination e/2

theorem double_of_twenty_one (h : ∀ k, 21 ≤ k → NoResidue k) (n : ℕ) : DoubleTest n := by
  apply double_of_eleven _ n
  intro k _
  rcases Nat.lt_or_ge k 21 with l|l
  · exact noResidue_twenty (by omega)
  exact h k l

def NetworkFailure : Prop :=
  ∃ k ≥ 21, ∃ g : Tri, Grade k g ∧ Residue g ∧ Excursion g ∧
    (∀ j ≤ 5, ∀ m (f : Tri), Grade j f → g ≠ timesQ m f) ∧
    ∃ M B, Restrictions k g M B

theorem network_of_sphere (h : SphereFailure) : NetworkFailure := by
  obtain ⟨k,_,g,p,q,e,w⟩ := h
  have ne : g ≠ 0 := by
    obtain ⟨t,x,y,_,u,_⟩ := e
    intro z
    rw [z] at u
    simp at u
  have l : 21 ≤ k := by
    by_contra! a
    exact ne (noResidue_twenty (by omega) g p q)
  exact ⟨k,l,g,p,q,e,w,restrict_all p q ne (by omega)⟩

theorem network_of_double_failure (bad : ¬DoubleTest n) : NetworkFailure := by
  unfold DoubleTest at bad
  push Not at bad
  obtain ⟨r,c,w⟩ := bad
  exact network_of_sphere (sphere_of_high (high_of_directional (double_failure c w)))

theorem iso_network (h : ¬TasakaSpec.IsomorphismAt (2*n+12)) :
    (∃ v : Rows n, Primitive v ∧ C₄ n v = 0 ∧ ¬Matched v) ∨ NetworkFailure :=
  (iso_sphere h).imp_right network_of_sphere

#print axioms TasakaFour.EvenRows.Graph.noResidue_twenty
#print axioms TasakaFour.EvenRows.Graph.parts_through_forty
#print axioms TasakaFour.EvenRows.Graph.order_forty_two
#print axioms TasakaFour.EvenRows.Graph.double_of_twenty_one
#print axioms TasakaFour.EvenRows.Graph.network_of_sphere
#print axioms TasakaFour.EvenRows.Graph.network_of_double_failure
#print axioms TasakaFour.EvenRows.Graph.iso_network
end
end TasakaFour.EvenRows.Graph
