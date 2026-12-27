import FourInitialLaw

/-! # Recovering the entire region from the values on one axis -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {u v : Triple.Form} {r m : ℕ}

def layerDiff (u : Triple.Form) (m : ℕ) : Triple.Form :=
  fun i j k => if i+j+k=m then diff u k i j else 0

def layerValue (u : Triple.Form) (m : ℕ) : Triple.Form :=
  fun i j k => if i+j+k=m then -u k j i else 0

namespace Initial
variable (p : Initial r u)
include p

theorem moment (z : ∀ i j k, i+j+k<m → u i j k = 0) (hr : m < r) :
    SymMom (layerDiff u (m+1)) (layerValue u m) := by
  constructor
  · intro i j k
    simp only [layerDiff,diff,show j+i+k=i+j+k by omega]
    split <;> ring
  · intro i j k
    simp only [layerDiff,diff,show j+k+i=i+j+k by omega,show k+i+j=i+j+k by omega,
      p.sym k i j,p.sym k j i,p.sym j i k]
    split <;> ring
  · intro i j k
    unfold layerValue
    rw [add_comm j i]
    split
    next h => rw [p.swap z hr.le k j i (by omega)]
    rfl
  · intro i j k
    rw [layerValue,layerValue,show i+k+j=i+j+k by omega,p.sym k j i]
  intro i j k
  by_cases t : i+j+k=m
  · have a := p.eqn k j (i+1) (by omega)
    have b : lowerSum (level (layerDiff u (m+1)) k) (i+1) j =
        lowerSum (diff u k) (i+1) j := by
      apply sum_congr rfl
      intro l hl
      have := mem_range.mp hl
      rw [level,layerDiff,ite_eq_left (by omega)]
    have c : (∑ l ∈ range i, bin (i+1) l * u k j l) = 0 := by
      apply sum_eq_zero
      intro l hl
      have := mem_range.mp hl
      rw [z _ _ _ (by omega),mul_zero]
    rw [sum_range_succ,c] at a
    rw [b,layerValue,ite_eq_left t]
    linear_combination a
  rw [layerValue,ite_eq_right t,mul_zero]
  apply sum_eq_zero
  intro l hl
  have := mem_range.mp hl
  rw [level,layerDiff,ite_eq_right (by omega),mul_zero]

theorem clear (h : ∀ i, u i 0 0 = 0) (m : ℕ) (hm : m < r) :
    ∀ i j k, i+j+k=m → u i j k = 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have z : ∀ i j k, i+j+k<m → u i j k = 0 := fun i j k t => ih _ t (by omega) i j k rfl
    intro i j k t
    have a := (p.moment z hm).classify k j i
    rw [layerValue,ite_eq_left (by omega),layerValue,h] at a
    simpa using a

theorem formula (i j k : ℕ) (e : i+j+k<r) : u i j k = pattern (axis u) i j k := by
  have t := p.sub (pattern_eqn (axis u) r)
  exact sub_eq_zero.mp (t.clear (fun a => by simp [pattern_axis]) _ e i j k rfl)

theorem boundary (i j k : ℕ) (e : i+j+k=r) :
    u i j k - pattern (axis u) i j k = u i k j - pattern (axis u) i k j := by
  have t := p.sub (pattern_eqn (axis u) r)
  exact t.swap (fun x y z h => sub_eq_zero.mpr (p.formula x y z h)) le_rfl i j k e

end Initial

#print axioms TasakaFour.Column.Curvature.Initial.formula
#print axioms TasakaFour.Column.Curvature.Initial.boundary
end
end TasakaFour.Column.Curvature
