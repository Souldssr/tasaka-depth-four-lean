import FourIsoAudit

/- Test the exact cutoff and preserve the hypotheses of the remaining reductions. -/
open TasakaSpec TasakaFour.EvenRows.Graph

example (N : ℕ) (h : N ≤ 109 ∨ N % 2 = 1) (v : S N → ℚ)
    (hv : Matrix.vecMul v (E N) = 0) :
    ∃! P : Poly, P ∈ W N ∧ Matrix.vecMul (coeffs P) (E N - 1) = v :=
  (checked N h).2 v hv

example : IsomorphismAt 108 := checked 108 (by decide)
example : IsomorphismAt 111 := checked 111 (by decide)

example : LinearClaim ↔ ∀ n, 49 ≤ n → TailTest n ∧ DoubleTest n :=
  linear_iff_split

example (tail : ∀ n, 49 ≤ n → TailTest n) (high : ∀ k, 25 ≤ k → NoResidue k) :
    LinearClaim := linear_of_tail_and_grade tail high

#print axioms TasakaSpec.checked
#print axioms TasakaSpec.linear_iff_split
#print axioms TasakaSpec.linear_of_tail_and_grade
