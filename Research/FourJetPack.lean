import FourJetColumns

/-! Evaluate integral polynomials at a large radix. Track the sum of the
absolute values of the coefficients by induction on signed monomials.
The monomial expansion need never be materialized inside the kernel. -/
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

def radix : ℤ := 2^300

inductive Pack : ℤ → (ℂ → ℂ) → ℤ → Prop
  | term (a : ℤ) (r : ℕ) : Pack (a*radix^r) (fun x => x^r*a) |a|
  | add {a b F G L M} : Pack a F L → Pack b G M → Pack (a+b) (fun x => F x + G x) (L+M)
  | mono {a F L M} : Pack a F L → L ≤ M → Pack a F M

namespace Pack
variable {A B L M : ℤ} {F G : ℂ → ℂ}

theorem nn (h : Pack A F L) : 0 ≤ L := by
  induction h with
  | term a r => exact abs_nonneg _
  | add _ _ a b => exact add_nonneg a b
  | mono _ l a => exact a.trans l

theorem cn (a : ℤ) : Pack a (fun _ => a) |a| := by simpa using term a 0
theorem id : Pack radix (fun x => x) 1 := by simpa using term 1 1

theorem neg (h : Pack A F L) : Pack (-A) (fun x => -F x) L := by
  induction h with
  | term a r => simpa only [neg_mul,Int.cast_neg,mul_neg,abs_neg] using term (-a) r
  | add _ _ a b => simpa only [neg_add] using a.add b
  | mono _ l a => exact a.mono l

theorem sub (h : Pack A F L) (q : Pack B G M) :
    Pack (A-B) (fun x => F x-G x) (L+M) := by
  simpa only [sub_eq_add_neg] using h.add q.neg

theorem byTerm (h : Pack A F L) (b : ℤ) (r : ℕ) :
    Pack (A*(b*radix^r)) (fun x => F x * (x^r*b)) (L*|b|) := by
  induction h with
  | term a i =>
    convert term (a*b) (i+r) using 1
    · rw [pow_add]; ring
    · funext x; rw [pow_add,Int.cast_mul]; ring
    rw [abs_mul]
  | add _ _ a c => simpa only [add_mul] using a.add c
  | mono _ l a => exact a.mono (mul_le_mul_of_nonneg_right l (abs_nonneg _))

theorem mul (h : Pack A F L) (q : Pack B G M) :
    Pack (A*B) (fun x => F x*G x) (L*M) := by
  induction q with
  | term b r => exact h.byTerm b r
  | add _ _ a b => simpa only [mul_add] using a.add b
  | mono _ l a => exact a.mono (mul_le_mul_of_nonneg_left l h.nn)

theorem pow (h : Pack A F L) (m : ℕ) : Pack (A^m) (fun x => F x^m) (L^m) := by
  induction m with
  | zero => simpa using cn 1
  | succ m a => simpa only [pow_succ] using a.mul h

end Pack

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.Pack.mul
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.Pack.pow
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
