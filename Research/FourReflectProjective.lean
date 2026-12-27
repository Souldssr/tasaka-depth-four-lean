import FourReflectDiagonal
import Mathlib.Algebra.Polynomial.RingDivision

/-! Count the multiplicities on four distinct lines. Reciprocal
symmetry treats the root at infinity without a change of chart. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

variable {P : ℂ[X]}

theorem other_axis (l : P.natDegree ≤ r) (nz : P ≠ 0)
    (s : ∀ x : ℂ, x ≠ 0 → x^r * P.eval x⁻¹ = P.eval x)
    (a : Polynomial.X^q ∣ P) : P.natDegree+q ≤ r := by
  have w : P = Polynomial.X^(r-P.natDegree)*P.reverse := by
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
    rw [eval_mul,eval_pow,eval_X,← t,mul_left_comm (x^(r-P.natDegree)),← pow_add,
      Nat.sub_add_cancel l,mul_comm (P.eval x⁻¹)]
    exact (s x a).symm
  by_contra! h
  obtain ⟨Z,e⟩ := a
  have b : P.coeff (r-P.natDegree) = 0 := by
    have v := congrArg (fun A : ℂ[X] => A.coeff (r-P.natDegree)) e
    simpa only [coeff_X_pow_mul',ite_eq_right (by omega : ¬ q ≤ r-P.natDegree)] using v
  have v := congrArg (fun A : ℂ[X] => A.coeff (0+(r-P.natDegree))) w
  rw [coeff_X_pow_mul,coeff_zero_reverse,zero_add,b] at v
  exact leadingCoeff_ne_zero.mpr nz v.symm

theorem count_three (nz : P ≠ 0) (a : Polynomial.X^q ∣ P)
    (b : (Polynomial.X-C 1)^m ∣ P) (c : (Polynomial.X-C (-1))^m ∣ P) :
    q+2*m ≤ P.natDegree := by
  have s : IsCoprime (Polynomial.X : ℂ[X]) (Polynomial.X-C 1) := ⟨1,-1,by simp only [C_1]; ring⟩
  have l : IsCoprime (Polynomial.X : ℂ[X]) (Polynomial.X-C (-1)) :=
    ⟨-1,1,by simp only [C_1,map_neg]; ring⟩
  have u : IsCoprime (Polynomial.X-C (1:ℂ)) (Polynomial.X-C (-1)) :=
    isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (by norm_num))
  have w := (s.pow.mul_left u.symm.pow).mul_dvd
    (l.pow.mul_dvd a c) b
  have i := natDegree_le_of_dvd w nz
  rw [natDegree_mul (mul_ne_zero (pow_ne_zero q X_ne_zero)
    (pow_ne_zero m (X_sub_C_ne_zero _))) (pow_ne_zero m (X_sub_C_ne_zero _)),
    natDegree_mul (pow_ne_zero q X_ne_zero) (pow_ne_zero m (X_sub_C_ne_zero _))] at i
  simp only [natDegree_pow,natDegree_X,natDegree_X_sub_C,mul_one] at i
  omega

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.other_axis
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.count_three
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
