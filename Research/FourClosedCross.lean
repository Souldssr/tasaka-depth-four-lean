import FourClosedBalance

/-! # The bracket image with symmetric last pair -/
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

theorem back_bracket_zero (q : Rows n) :
    back n (allBrackets n q) = 0 ↔ PairZero (values q) := by
  constructor
  · intro h a b c d
    apply sub_eq_zero.mp
    rw [← allBrackets_values,← allBrackets_values,← back_at,h]
    simp [values]
  intro h
  funext v
  rw [← values_at (back n (allBrackets n q)) v,back_at,
    allBrackets_values,allBrackets_values,h,sub_self,Pi.zero_apply]

theorem closed_intersection (n : ℕ) :
    closedSpace n = ker (back n) ⊓ bracketImage n := by
  ext v
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨e,_,s⟩ := mem_pure.mp u.property
    exact ⟨mem_ker.mpr ((back_bracket_zero u.val).mpr s),
      ⟨⟨u.val,mem_ker.mpr (vanishes_iff.mp e)⟩,rfl⟩⟩
  rintro ⟨h,u,rfl⟩
  have hu := vanishes_iff.mpr (mem_ker.mp u.property)
  obtain ⟨q,⟨e,p,b⟩,_⟩ := canonical hu
  have a := bracket_equality.mp b
  have s := (back_bracket_zero q).mp (by rw [a]; exact mem_ker.mp h)
  exact ⟨⟨q,mem_pure.mpr ⟨e,p,s⟩⟩,a⟩

def crossRank (n : ℕ) : ℕ := finrank ℚ (range ((Recovery.back n).domRestrict (bracketImage n)))

theorem cross_balance (n : ℕ) :
    crossRank n + finrank ℚ (closedSpace n) = finrank ℚ (bracketImage n) := by
  rw [closed_intersection,← restrict_nullity,crossRank,finrank_range_add_finrank_ker]

#print axioms TasakaFour.Column.Curvature.back_bracket_zero
#print axioms TasakaFour.Column.Curvature.closed_intersection
#print axioms TasakaFour.Column.Curvature.cross_balance
end
end TasakaFour.Column.Curvature
