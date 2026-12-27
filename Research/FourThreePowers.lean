import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Coprime.Lemmas

/-! # A degree bound for a relation between three powers -/
namespace TasakaFour.Lacuna
noncomputable section
open Polynomial
variable {p k : ℕ} {A B : ℚ[X]}

private theorem go (hk : k < p) (h : derivative^[k] A = 0)
    (bd : B.natDegree + k < 2*p) (u : X^p ∣ B) (v : (X+1)^p ∣ A+B) :
    B = 0 := by
  induction k generalizing A B p with
  | zero =>
    simp only [Function.iterate_zero_apply] at h
    rw [h,zero_add] at v
    have c : IsCoprime (X : ℚ[X]) (X+1) := ⟨-1,1,by ring⟩
    have e := (c.pow (m:=p) (n:=p)).mul_dvd u v
    by_contra nz
    have d := natDegree_le_of_dvd e nz
    have a : ((X:ℚ[X])+1).natDegree = 1 := by simp
    have q : (X:ℚ[X])+1 ≠ 0 := by intro e; rw [e,natDegree_zero] at a; contradiction
    rw [natDegree_mul (pow_ne_zero p X_ne_zero) (pow_ne_zero p q),natDegree_pow,natDegree_X,
      natDegree_pow,a] at d
    simp only [mul_one] at d
    omega
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h
    have q : (X+1)^(p-1) ∣ A.derivative+B.derivative := by
      rw [← map_add]
      exact pow_sub_one_dvd_derivative_of_pow_dvd v
    have z : B.derivative = 0 := ih (p:=p-1) (by omega) h
      (by have := natDegree_derivative_le B; omega)
      (pow_sub_one_dvd_derivative_of_pow_dvd u) q
    by_contra nz
    have d := natDegree_le_of_dvd u nz
    rw [natDegree_pow,natDegree_X,derivative_eq_zero.mp z] at d
    omega

theorem three_powers (hk : k < p) (h : A.natDegree < k) (bd : B.natDegree + k < 2*p)
    (u : X^p ∣ B) (v : (X+1)^p ∣ A+B) : A = 0 ∧ B = 0 := by
  have z := go hk (iterate_derivative_eq_zero h) bd u v
  refine ⟨?_,z⟩
  rw [z,add_zero] at v
  by_contra nz
  have d := natDegree_le_of_dvd v nz
  have a : ((X:ℚ[X])+1).natDegree = 1 := by simp
  rw [natDegree_pow,a,mul_one] at d
  omega

#print axioms TasakaFour.Lacuna.three_powers
end
end TasakaFour.Lacuna
