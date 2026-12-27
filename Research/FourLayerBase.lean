import FourLayerBand

/-! Read the first two scalar coefficients of the invariant power U^k
and isolate a remainder with vanishing constant coefficient. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

namespace Layer
variable {k n a b i : ℕ}

theorem row_base (p : Grade k g) : row g 0 = g 0 1 := by
  funext y
  exact extract_zero (on_line p.poly var1 (cn1 1) (cn1 y))

theorem first_entry (p : Grade k g) : entry g 0 0 = g 0 1 0 := by
  rw [entry,row_base p]
  exact extract_zero (on_line p.poly (cn1 0) (cn1 1) var1)

theorem base_pair (k : ℕ) (c : ℂ) :
    extract 1 (basic k c 0 1) = -(k:ℂ)*c ∧
    extract 2 (basic k c 0 1) = (k:ℂ)*(k+1)/2*c := by
  induction k with
  | zero =>
    have e : basic 0 c 0 1 = fun _ => c := by funext y; simp [basic]
    rw [e,(Cap.const 0 c).zeroAbove (by decide : 0 < 1),
      (Cap.const 0 c).zeroAbove (by decide : 0 < 2)]
    simp
  | succ k ih =>
    have p : Poly1 (basic k c 0 1) := on_line (gradeBasic k c).poly (cn1 0) (cn1 1) var1
    have i : extract 0 (basic k c 0 1) = c := by rw [extract_zero p]; simp [basic]
    have e : basic (k+1) c 0 1 = fun y => basic k c 0 1 y - y^1*basic k c 0 1 y +
        y^2*basic k c 0 1 y := by
      funext y
      simp only [basic,pow_succ _ k]
      ring
    rw [e,read_plus,read_minus,read_plus,read_minus,extract_shift p 1 0,
      extract_low p (by decide : 1 < 2),extract_shift p 1 1,extract_shift p 2 0,
      i,ih.1,ih.2,Nat.cast_succ]
    constructor <;> ring

def rest0 (k : ℕ) (g : Tri) : Tri :=
  fun t x y => g t x y - basic k (entry g 0 0) t x y

theorem origin (p : Grade k g) : Before k 1 (rest0 k g) := by
  intro i j l _
  rw [show i=0 by omega,show j=0 by omega,
    first_entry (show Grade k (rest0 k g) from p.sub (gradeBasic k (entry g 0 0))),rest0,first_entry p]
  simp [basic]

theorem next_band (p : Grade k g) (t x : ℂ) :
    band 1 (rest0 k g) t x =
      x^2 * (entry g 0 1 - (k:ℂ)*(k+1)/2*entry g 0 0) + t^2 * entry g 1 0 := by
  let c := entry g 0 0
  have e : entry (rest0 k g) 0 1 = entry g 0 1 - (k:ℂ)*(k+1)/2*c := by
    rw [entry,entry,row_base (show Grade k (rest0 k g) from p.sub (gradeBasic k c)),row_base p,Nat.mul_one]
    change extract 2 (fun y => g 0 1 y - basic k c 0 1 y) = _
    rw [read_minus,(base_pair k c).2]
  have b : row (rest0 k g) 1 = row g 1 := by
    funext y
    simp only [row,rest0,read_minus]
    change extract 2 (fun x => g x 1 y) - extract 2 (fun _ => basic k c 0 1 y) = _
    rw [(Cap.const 0 (basic k c 0 1 y)).zeroAbove (by decide : 0 < 2),sub_zero]
  have d : entry (rest0 k g) 1 0 = entry g 1 0 := by rw [entry,entry,b]
  simp [band,Finset.sum_range_succ,e,d,c]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.first_entry
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.base_pair
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.next_band
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
