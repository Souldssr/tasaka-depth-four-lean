import FourReflectTransfer
import Mathlib.Algebra.Polynomial.Reverse

/-! The first nonzero t-slice is an alternating binary form. Its
dehomogenization has two equally deep roots and three other roots.
This gives a lower bound complementary to the interpolation bound. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

variable {P : ℂ[X]}

theorem reciprocal_axis (l : P.natDegree ≤ r)
    (s : ∀ x : ℂ, x ≠ 0 → x^r * P.eval x⁻¹ = -P.eval x) :
    Polynomial.X^(r-P.natDegree) ∣ P := by
  refine ⟨-P.reverse,?_⟩
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_univ.sdiff (Set.finite_singleton (0:ℂ))).mono
  intro x hx
  have a : x ≠ 0 := hx.2
  let : Invertible x := invertibleOfNonzero a
  have e := eval₂_reverse_mul_pow (RingHom.id ℂ) x⁻¹ P
  rw [invOf_eq_inv,inv_inv,eval₂_id,eval₂_id,inv_pow] at e
  have t : P.eval x⁻¹ * x^P.natDegree = P.reverse.eval x := by
    rw [← e, mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ a),mul_one]
  change P.eval x = _
  rw [eval_mul,eval_pow,eval_X,eval_neg,← t,mul_neg,mul_left_comm (x^(r-P.natDegree)),← pow_add,
    Nat.sub_add_cancel l,mul_comm (P.eval x⁻¹)]
  linear_combination s x a

theorem paired_axes (l : P.natDegree ≤ r)
    (s : ∀ x : ℂ, x ≠ 0 → x^r * P.eval x⁻¹ = -P.eval x)
    (h : ∀ x : ℂ, P.eval (1-x) = -P.eval x) :
    (Polynomial.X*(1-Polynomial.X))^(r-P.natDegree) ∣ P := by
  have e := reciprocal_axis l s
  have z : IsCoprime (Polynomial.X : ℂ[X]) (1-Polynomial.X) :=
    ⟨1,1,by ring⟩
  rw [mul_pow]
  apply z.pow.mul_dvd e
  obtain ⟨a,v⟩ := e
  refine ⟨-a.comp (1-Polynomial.X),?_⟩
  apply Polynomial.funext
  intro x
  have c := h x
  conv_lhs at c => rw [v,eval_mul,eval_pow,eval_X]
  rw [eval_mul,eval_pow,eval_neg,eval_comp,eval_sub,eval_one,eval_X]
  linear_combination c

theorem three_roots (nz : P ≠ 0) (k : ℕ)
    (a : (Polynomial.X*(1-Polynomial.X))^k ∣ P)
    (x : P.eval (-1) = 0) (y : P.eval 2 = 0) (z : P.eval (1/2) = 0) :
    2*k+3 ≤ P.natDegree := by
  obtain ⟨Q,e⟩ := a
  have n : Q ≠ 0 := by intro v; rw [v,mul_zero] at e; exact nz e
  have zero (t : ℂ) (i : t*(1-t) ≠ 0) (j : P.eval t = 0) : Q.eval t = 0 := by
    rw [e,eval_mul,eval_pow,eval_mul,eval_sub,eval_one,eval_X] at j
    exact (mul_eq_zero.mp j).resolve_left (pow_ne_zero _ i)
  have v : 3 ≤ Q.natDegree := by
    by_contra! l
    apply n
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q {(-1:ℂ),2,1/2}
    · intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl
      · exact zero _ (by norm_num) x
      · exact zero _ (by norm_num) y
      exact zero _ (by norm_num) z
    have a : #({(-1:ℂ),2,1/2} : Finset ℂ) = 3 := by
      rw [card_insert_of_notMem (by norm_num),card_insert_of_notMem (by norm_num),
        card_singleton]
    rwa [a]
  have w : (1-Polynomial.X : ℂ[X]).natDegree = 1 := by
    rw [← natDegree_neg,neg_sub,← C_1,natDegree_X_sub_C]
  have u : (1-Polynomial.X : ℂ[X]) ≠ 0 := by
    intro g
    rw [g,natDegree_zero] at w
    contradiction
  rw [e,natDegree_mul (pow_ne_zero k (mul_ne_zero X_ne_zero u)) n,
    natDegree_pow,natDegree_mul X_ne_zero u,natDegree_X,w]
  omega

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.reciprocal_axis
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.paired_axes
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.three_roots
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
