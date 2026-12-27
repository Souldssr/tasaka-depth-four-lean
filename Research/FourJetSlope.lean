import FourLayerCriterion

/-! Finite differences for the eight layers m=0 through 7. The bound
27 allows the two V levels and the separate V squared column at k=n+9. -/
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

namespace Jet

def Slope (A : Family) : Prop :=
  ∀ l n, Cap (2*n+27+l) (steps A l n)

variable {A B : Family}

theorem Slope.add (p : Slope A) (q : Slope B) :
    Slope (fun n d => A n d + B n d) := by
  have e (l n : ℕ) (d : ℂ) : steps (fun n d => A n d + B n d) l n d =
      steps A l n d + steps B l n d := by
    induction l generalizing n with
    | zero => rfl
    | succ l ih => simp only [steps,ih]; ring
  exact fun l n => by rw [funext (e l n)]; exact (p l n).add (q l n)

theorem Slope.sub (p : Slope A) (q : Slope B) :
    Slope (fun n d => A n d - B n d) := by
  have e (l n : ℕ) (d : ℂ) : steps (fun n d => A n d - B n d) l n d =
      steps A l n d - steps B l n d := by
    induction l generalizing n with
    | zero => rfl
    | succ l ih => simp only [steps,ih]; ring
  exact fun l n => by rw [funext (e l n)]; exact (p l n).sub (q l n)

theorem Slope.times (p : Slope A) (u : ℂ) :
    Slope (fun n d => u*A n d) := by
  have e (l n : ℕ) (d : ℂ) : steps (fun n d => u*A n d) l n d = u*steps A l n d := by
    induction l generalizing n with
    | zero => rfl
    | succ l ih => simp only [steps,ih]; ring
  exact fun l n => by rw [funext (e l n)]; exact (p l n).times u

theorem Slope_power {H U : ℂ → ℂ} (p : Cap 27 H) (q : Cap 2 U)
    (r : Cap 1 (fun d => U d - d^2)) :
    Slope (fun n d => H d * U d^n) := by
  have e (l n : ℕ) (d : ℂ) : steps (fun n d => H d * U d^n) l n d =
      H d * U d^n * (U d - d^2)^l := by
    induction l generalizing n with
    | zero => simp [steps]
    | succ l ih => simp only [steps,ih,pow_succ]; ring
  intro l n
  rw [funext (e l n),show 2*n+27+l = 27+n*2+l by omega]
  simpa only [mul_one] using (p.mul (pow_cap q n)).mul (pow_cap r l)

theorem scan_diff (p : Slope A) (s l n : ℕ) :
    diff (scan A s) l n = extract (2*n+s+2*l) (steps A l n) := by
  induction l generalizing n with
  | zero => rfl
  | succ l ih =>
    simp only [diff,ih,steps,read_minus]
    rw [show 2*n+s+2*(l+1) = 2+(2*n+s+2*l) by omega,
      extract_shift (p l n).poly,show 2*(n+1)+s+2*l = 2+(2*n+s+2*l) by omega]

theorem scan_sixteen (p : Slope A) (b : 12 ≤ n) (k : ℕ) : diff (scan A n) 16 k = 0 := by
  rw [scan_diff p]
  exact (p 16 k).zeroAbove (by omega)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.Slope_power
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.scan_sixteen
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
