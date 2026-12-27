import FourMatch

/-! # From an arbitrary period row to the original polynomial identity -/
namespace TasakaSpec
noncomputable section
open TasakaFour hiding X
open MvPolynomial Finset
variable {N : ℕ}

def fromRow (r : V N) : Poly :=
  ∑ u : S N, monomial (powers u) (r ((index N).symm u))

theorem row_fromRow (r : V N) : coeffs (fromRow r) ∘ index N = r := by
  rw [fromRow,recover]
  funext u
  exact congrArg r ((index N).symm_apply_apply u)

theorem fromRow_row {p : Poly} (hp : p ∈ W N) :
    fromRow (coeffs p ∘ index N) = p := by
  conv => rhs; rw [reconstruct hp]
  simp only [fromRow,Function.comp_apply,Equiv.apply_symm_apply]

theorem eval_fromRow (r : V N) (x y z w : ℂ) :
    aeval ![x,y,z,w] (fromRow r) = oddForm r x y z w := by
  rw [fromRow,map_sum,← (index N).sum_comp,oddForm]
  apply sum_congr rfl
  intro u _
  rw [aeval_monomial,Finsupp.prod_fintype _ _ (by intro; rw [pow_zero]),
    Fin.prod_univ_four,mul_assoc,mul_assoc,(index N).symm_apply_apply]
  rfl

theorem complex_ext {p q : Poly}
    (h : ∀ x y z w : ℂ, aeval ![x,y,z,w] p = aeval ![x,y,z,w] q) : p = q := by
  apply MvPolynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  apply MvPolynomial.funext
  intro u
  rw [eval_map,eval_map]
  have hu : u = ![u 0,u 1,u 2,u 3] := by funext i; fin_cases i <;> rfl
  rw [hu]
  exact h _ _ _ _

theorem mem_fromRow {r : V N} (hr : OddPeriod r) : fromRow r ∈ W N := by
  refine ⟨⟨r ∘ (index N).symm,rfl⟩,?_⟩
  apply complex_ext
  intro x y z w
  rw [map_sub,aeval_bind₁,aeval_bind₁]
  have sub (i : Fin 4) (a : ℂ) (g : (![x,y,z,w] : Fin 4 → ℂ) i = a) :
      (fun j => aeval ![x,y,z,w] ((![X 1 - X 0, X i, X 2, X 3] : Fin 4 → Poly) j)) =
        ![y-x,a,z,w] := by
    funext j
    fin_cases j
    · change aeval ![x,y,z,w] (X 1 - X 0 : Poly) = y-x
      rw [map_sub,aeval_X,aeval_X]
      rfl
    · exact (aeval_X _ i).trans g
    · exact aeval_X _ 2
    · exact aeval_X _ 3
  rw [sub 1 y rfl,sub 0 x rfl,eval_fromRow,eval_fromRow,eval_fromRow]
  exact hr x y z w

theorem fromRow_iff (r : V N) : fromRow r ∈ W N ↔ OddPeriod r := by
  refine ⟨fun h => ?_,mem_fromRow⟩
  have h' := period h
  rwa [row_fromRow] at h'

#print axioms TasakaSpec.fromRow_iff

end
end TasakaSpec
