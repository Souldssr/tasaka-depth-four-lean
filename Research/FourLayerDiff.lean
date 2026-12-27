import FourLayerBand

/-! Taking a forward difference in the exponent subtracts d squared
from the common monic quadratic. Eight differences annihilate all four probes. -/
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

abbrev Family := ℕ → ℂ → ℂ

def steps (A : Family) : ℕ → Family
  | 0 => A
  | l+1 => fun n d => steps A l (n+1) d - d^2 * steps A l n d

def diff (A : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0 => A
  | l+1 => fun n => diff A l (n+1) - diff A l n

def slope (A : Family) : Prop :=
  ∀ l n, Cap (2*n+15+l) (steps A l n)

variable {A B : Family}

theorem slope.add (p : slope A) (q : slope B) :
    slope (fun n d => A n d + B n d) := by
  have e (l n : ℕ) (d : ℂ) : steps (fun n d => A n d + B n d) l n d =
      steps A l n d + steps B l n d := by
    induction l generalizing n with
    | zero => rfl
    | succ l ih => simp only [steps,ih]; ring
  exact fun l n => by rw [funext (e l n)]; exact (p l n).add (q l n)

theorem slope.sub (p : slope A) (q : slope B) :
    slope (fun n d => A n d - B n d) := by
  have e (l n : ℕ) (d : ℂ) : steps (fun n d => A n d - B n d) l n d =
      steps A l n d - steps B l n d := by
    induction l generalizing n with
    | zero => rfl
    | succ l ih => simp only [steps,ih]; ring
  exact fun l n => by rw [funext (e l n)]; exact (p l n).sub (q l n)

theorem slope.times (p : slope A) (u : ℂ) :
    slope (fun n d => u*A n d) := by
  have e (l n : ℕ) (d : ℂ) : steps (fun n d => u*A n d) l n d = u*steps A l n d := by
    induction l generalizing n with
    | zero => rfl
    | succ l ih => simp only [steps,ih]; ring
  exact fun l n => by rw [funext (e l n)]; exact (p l n).times u

theorem pow_cap {a : ℂ → ℂ} (p : Cap r a) (n : ℕ) :
    Cap (n*r) (fun d => a d^n) := by
  induction n with
  | zero => simpa only [zero_mul,pow_zero] using Cap.const 0 1
  | succ n ih =>
    simp only [Nat.succ_mul,pow_succ]
    exact ih.mul p

theorem slope_power {H U : ℂ → ℂ} (p : Cap 15 H) (q : Cap 2 U)
    (r : Cap 1 (fun d => U d - d^2)) :
    slope (fun n d => H d * U d^n) := by
  have e (l n : ℕ) (d : ℂ) : steps (fun n d => H d * U d^n) l n d =
      H d * U d^n * (U d - d^2)^l := by
    induction l generalizing n with
    | zero => simp [steps]
    | succ l ih => simp only [steps,ih,pow_succ]; ring
  intro l n
  rw [funext (e l n),show 2*n+15+l = 15+n*2+l by omega]
  simpa only [mul_one] using (p.mul (pow_cap q n)).mul (pow_cap r l)

def scan (A : Family) (s n : ℕ) := extract (2*n+s) (A n)

theorem scan_diff (p : slope A) (s l n : ℕ) :
    diff (scan A s) l n = extract (2*n+s+2*l) (steps A l n) := by
  induction l generalizing n with
  | zero => rfl
  | succ l ih =>
    simp only [diff,ih,steps,read_minus]
    rw [show 2*n+s+2*(l+1) = 2+(2*n+s+2*l) by omega,
      extract_shift (p l n).poly,show 2*(n+1)+s+2*l = 2+(2*n+s+2*l) by omega]

theorem scan_eight (p : slope A) (b : 8 ≤ n) (k : ℕ) : diff (scan A n) 8 k = 0 := by
  rw [scan_diff p]
  exact (p 8 k).zeroAbove (by omega)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.slope_power
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.scan_eight
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
