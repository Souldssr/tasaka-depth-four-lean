import FourThreePowers
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination

/-! # A sparse periodic relation supported near the two ends -/
namespace TasakaFour.Lacuna
noncomputable section
open Polynomial Finset
variable {h r : ℕ} {w : ℕ → ℚ}

def spoke (h r : ℕ) (w : ℕ → ℚ) (u v : ℚ[X]) : ℚ[X] :=
  ∑ i ∈ range (h+1), C (w i) * (u^(2*(i+1)) * v^(2*(r-i+1)))

private theorem total (le : h ≤ r) (u v : ℚ[X]) (a : u.natDegree ≤ 1)
    (b : v.natDegree ≤ 1) : (spoke h r w u v).natDegree ≤ 2*r+4 := by
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro i hi
  have := mem_range.mp hi
  apply (natDegree_mul_le).trans
  rw [natDegree_C,zero_add]
  apply natDegree_mul_le.trans
  rw [natDegree_pow,natDegree_pow]
  have z := Nat.mul_le_mul_left (2*(i+1)) a
  have y := Nat.mul_le_mul_left (2*(r-i+1)) b
  omega

private theorem low (u : ℚ[X]) (a : u.natDegree ≤ 1) :
    (spoke h r w u 1).natDegree ≤ 2*h+2 := by
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro i hi
  have := mem_range.mp hi
  rw [one_pow,mul_one]
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add,natDegree_pow]
  have z := Nat.mul_le_mul_left (2*(i+1)) a
  omega

private theorem high (h r : ℕ) (w : ℕ → ℚ) (u v : ℚ[X]) :
    v^(2*(r-h+1)) ∣ spoke h r w u v := by
  unfold spoke
  apply Finset.dvd_sum
  intro i hi
  have := mem_range.mp hi
  apply dvd_mul_of_dvd_right
  apply dvd_mul_of_dvd_right
  exact pow_dvd_pow _ (by omega)

theorem low_zero (l : 3*h+2 ≤ r)
    (z : spoke h r w X 1 - spoke h r w 1 X + (spoke h r w 1 (X+1) -
      spoke h r w (X+1) 1) + (spoke h r w (X+1) X - spoke h r w X (X+1)) = 0) :
    spoke h r w X 1 = spoke h r w (X+1) 1 := by
  have a : ((X:ℚ[X])+1).natDegree ≤ 1 := by
    simp
  let A := spoke h r w X 1 - spoke h r w (X+1) 1
  let B := spoke h r w (X+1) X - spoke h r w 1 X
  have t : A+B = spoke h r w X (X+1) - spoke h r w 1 (X+1) := by
    dsimp [A,B]
    linear_combination z
  have u : A.natDegree ≤ 2*h+2 :=
    natDegree_sub_le _ _ |>.trans (max_le (low _ natDegree_X_le) (low _ a))
  have v : B.natDegree ≤ 2*r+4 :=
    natDegree_sub_le _ _ |>.trans (max_le (total (by omega) _ _ a natDegree_X_le)
      (total (by omega) _ _ (by simp) natDegree_X_le))
  have e : A=0 := (three_powers (p:=2*(r-h+1)) (k:=2*h+3) (A:=A) (B:=B)
    (by omega) (by omega) (by omega) (dvd_sub (high _ _ _ _ _) (high _ _ _ _ _))
    (by rw [t]; exact dvd_sub (high _ _ _ _ _) (high _ _ _ _ _))).1
  exact sub_eq_zero.mp e

theorem simple_zero (l : 3*h+2 ≤ r)
    (z : spoke h r w X 1 - spoke h r w 1 X + (spoke h r w 1 (X+1) -
      spoke h r w (X+1) 1) + (spoke h r w (X+1) X - spoke h r w X (X+1)) = 0) :
    ∀ i ≤ h, w i = 0 := by
  have t := low_zero l z
  have rts (m : ℕ) : (spoke h r w X 1).eval (m:ℚ) = 0 := by
    induction m with
    | zero => simp [spoke,eval_finsetSum]
    | succ m ih =>
      have e := congrArg (Polynomial.eval (m:ℚ)) t
      rw [← ih,Nat.cast_succ]
      simpa only [spoke,eval_finsetSum,eval_mul,eval_pow,eval_X,eval_one,
        eval_C,eval_add] using e.symm
  have u : spoke h r w X 1 = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    exact (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℚ))).mono
      (by rintro _ ⟨i,rfl⟩; exact rts i)
  intro i hi
  have e := congrArg (fun p : ℚ[X] => p.coeff (2*(i+1))) u
  simp only [spoke,one_pow,mul_one,finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero] at e
  rw [sum_eq_single_of_mem i (mem_range.mpr (by omega))] at e
  · simpa using e
  intro j _ ne
  split_ifs <;> first | rfl | omega

#print axioms TasakaFour.Lacuna.simple_zero
end
end TasakaFour.Lacuna
