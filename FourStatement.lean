import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin

/-!
# Independent statement of Tasaka injectivity at depth four

Only mathlib is imported. This specification uses the polynomial action
in Dietze–Manai–Nöbel–Wagner §2.2, before its binomial expansion. The
degree of the inserted monomial is even. Fin.succAbove skips precisely
the variable omitted in the defining formula.
-/

namespace TasakaSpec
noncomputable section
open MvPolynomial
variable {N : ℕ}

/-- Ordered quadruples of odd integers at least 3 summing to N. -/
abbrev S (N : ℕ) := {u : Fin 4 → Fin (N+1) //
  (∀ i, 3 ≤ (u i).val ∧ (u i).val % 2 = 1) ∧ ∑ i, (u i).val = N}

abbrev Poly := MvPolynomial (Fin 4) ℚ

def powers (u : S N) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (u.val i).val - 1

def coeffs (P : Poly) (u : S N) : ℚ := P.coeff (powers u)

/-- Restricted totally even homogeneous polynomials with the period identity
expressed as an equality in the rational polynomial ring. -/
def W (N : ℕ) : Set Poly := {P |
  (∃ c : S N → ℚ, P = ∑ u, monomial (powers u) (c u)) ∧
  P = bind₁ ![X 1 - X 0, X 1, X 2, X 3] P -
      bind₁ ![X 1 - X 0, X 0, X 2, X 3] P}

def tail (u : S N) (x : Fin 3 → Poly) : Poly :=
  x 0 ^ (powers u 1) * (x 1 ^ (powers u 2) * x 2 ^ (powers u 3))

def ihara (u : S N) : Poly :=
  X 0 ^ (powers u 0) * tail u (X ∘ Fin.succ) +
    ∑ i : Fin 3, ((X i.succ - X i.castSucc) ^ (powers u 0) *
        tail u (X ∘ i.succ.succAbove) -
      (X i.castSucc - X i.succ) ^ (powers u 0) *
        tail u (X ∘ i.castSucc.succAbove))

def E (N : ℕ) : Matrix (S N) (S N) ℚ :=
  Matrix.of fun u v => (ihara u).coeff (powers v)

def imageRow (N : ℕ) (P : Poly) := Matrix.vecMul (coeffs P) (E N - 1)

/-- Equation (3.1) lands in the left kernel and is injective for all N. -/
def Claim : Prop := ∀ N : ℕ,
  (∀ P ∈ W N, Matrix.vecMul (imageRow N P) (E N) = 0) ∧
  Set.InjOn (imageRow N) (W N)

end
end TasakaSpec
