import BrownInclude
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/- Realize a tensor as a rational ternary form. Its support is strictly
   inside the positive octant. The coefficients can be read back directly. -/
namespace BrownThree
noncomputable section
open MvPolynomial Finset
variable {n : ℕ}

abbrev Form3 := MvPolynomial (Fin 3) ℚ

def powers3 (u : Idx n) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![2*(u.a+1),2*(u.b+1),2*(u.c+1)]

def asForm (r : Coeff n) : Form3 := ∑ u, monomial (powers3 u) (r u)

theorem powers3_pos (u : Idx n) (i : Fin 3) : 0 < powers3 u i := by
  fin_cases i <;> simp [powers3]

theorem powers3_inj : Function.Injective (@powers3 n) := by
  intro u v h
  have a := DFunLike.congr_fun h 0
  have b := DFunLike.congr_fun h 1
  have c := DFunLike.congr_fun h 2
  simp [powers3] at a b c
  exact Idx.ext a b c

theorem asForm_homogeneous (r : Coeff n) : (asForm r).IsHomogeneous (2*(n+3)) := by
  apply IsHomogeneous.sum
  intro u _
  apply isHomogeneous_monomial
  have e : (powers3 u).support = univ := by
    ext i
    simp only [Finsupp.mem_support_iff,mem_univ,iff_true]
    exact (powers3_pos _ _).ne'
  rw [Finsupp.degree_apply,e,Fin.sum_univ_three]
  change 2*(u.a+1)+2*(u.b+1)+2*(u.c+1)=2*(n+3)
  have := u.total
  omega

theorem asForm_coeff (r : Coeff n) (u : Idx n) : (asForm r).coeff (powers3 u) = r u := by
  simp only [asForm,coeff_sum,coeff_monomial,powers3_inj.eq_iff,sum_ite_eq',
    mem_univ,ite_true]

theorem asForm_eval (r : Coeff n) (x : Fin 3 → ℚ) :
    (aeval x (asForm r) : ℂ) = encode n r (x 0) (x 1) (x 2) := by
  rw [aeval_eq_eval,asForm,map_sum,Rat.cast_sum,encode,combine_eval]
  apply sum_congr rfl
  intro u _
  rw [eval_monomial,Finsupp.prod_fintype _ _ (by intro; rw [pow_zero]),
    Fin.prod_univ_three]
  simp only [Rat.cast_mul,Rat.cast_pow,mon,powE,mul_assoc]
  rfl

theorem asForm_bind (r : Coeff n) (x : Fin 3 → ℚ) (g : Fin 3 → Form3) :
    (aeval x (bind₁ g (asForm r)) : ℂ) = encode n r
      (aeval x (g 0) : ℚ) (aeval x (g 1) : ℚ) (aeval x (g 2) : ℚ) := by
  rw [aeval_bind₁,asForm_eval]

theorem form_ext {f g : Form3}
    (h : ∀ x : Fin 3 → ℚ, (aeval x f : ℂ) = (aeval x g : ℂ)) : f = g := by
  apply MvPolynomial.funext
  intro x
  apply Rat.cast_injective (α := ℂ)
  simpa only [aeval_eq_eval] using h x

end
end BrownThree
