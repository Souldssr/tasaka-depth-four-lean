import FourEndBandsFailure

/-! # A uniform reserve for the lower and upper bounds on the last maximum -/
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

namespace BothFit

theorem base (hn : 48≤n) : BothFit n 0 0 := by
  refine ⟨by omega,by omega,?_⟩
  have a : Nat.choose 3 3 = 1 := by decide
  rw [show 0+3=3 from rfl,a]
  have := joint_reserve hn
  omega

set_option maxHeartbeats 1500000 in
theorem long (hn : 144≤n) (h : 15*r+90 ≤ n) : BothFit n r (2*r) := by
  refine ⟨by omega,by omega,?_⟩
  obtain ⟨v,rfl⟩ : ∃ v, n = v + 144 := ⟨n-144,by omega⟩
  have a : 15*r ≤ v+54 := by omega
  have b := quad_count r
  have c := quad_count (2*r)
  linarith only [JointCost.lower (v+144),JointCost.upper hn,a,
    Nat.pow_le_pow_left a 2,Nat.pow_le_pow_left a 3,b,c,
    Nat.zero_le v,Nat.zero_le (v^2),Nat.zero_le (v^3)]

end BothFit

def bandSet (n : ℕ) : Finset ℕ := by
  classical
  exact (range (n+1)).filter (fun i => BothFit n i (2*i))

theorem bandSet_mem : r ∈ bandSet n ↔ BothFit n r (2*r) := by
  classical
  unfold bandSet
  rw [mem_filter,mem_range]
  exact and_iff_right_of_imp (fun h => by have := h.1; omega)

def radius (n : ℕ) := (bandSet n).sup id

theorem radius_fit (hn : 48≤n) : BothFit n (radius n) (2*radius n) := by
  have z : (bandSet n).Nonempty := ⟨0,bandSet_mem.mpr (BothFit.base hn)⟩
  obtain ⟨r,hr,t⟩ := exists_max_image (bandSet n) id z
  have e : radius n = r := le_antisymm (Finset.sup_le t) (Finset.le_sup (f:=id) hr)
  rw [e]
  exact bandSet_mem.mp hr

theorem radius_lower (hn : 144 ≤ n) : (n-90)/15 ≤ radius n :=
  Finset.le_sup (f:=id) (bandSet_mem.mpr (BothFit.long (r:=(n-90)/15) hn (by omega)))

theorem radius_failure (hn : 48≤n) (bad : ¬ TasakaSpec.IsomorphismAt (2*n+12)) :
    ∃ (q : Rows n) (A B C D : ℕ), SeparateWitness q ∧ Peaks q A B C D ∧
      n+radius n < 3*D ∧ D+2*radius n < n :=
  end_bands_failure (radius_fit hn) bad

#print axioms TasakaFour.Column.Curvature.BothFit.long
#print axioms TasakaFour.Column.Curvature.radius_fit
#print axioms TasakaFour.Column.Curvature.radius_lower
#print axioms TasakaFour.Column.Curvature.radius_failure
end
end TasakaFour.Column.Curvature
