import FourAudit
import FourIntersection

/- Consumer checks. These statements are outside the library. -/
open TasakaSpec

example (N : ℕ) (P : Poly) (hp : P ∈ W N) :
    Matrix.vecMul (Matrix.vecMul (coeffs P) (E N - 1)) (E N) = 0 :=
  (solved N).1 P hp

example (N : ℕ) (P Q : Poly) (hp : P ∈ W N) (hq : Q ∈ W N)
    (same : Matrix.vecMul (coeffs P) (E N - 1) =
      Matrix.vecMul (coeffs Q) (E N - 1)) : P = Q :=
  (solved N).2 hp hq same

open TasakaFour in
example (N : ℕ) : P₂₃ N ⊓ (P₁₂ N ⊔ P₃₄ N) = ⊥ :=
  middle_intersection N

#print axioms TasakaSpec.solved
#print axioms TasakaFour.middle_intersection
#print axioms TasakaFour.Finite.all_checked
#print axioms TasakaFour.Finite.kernel_checked
