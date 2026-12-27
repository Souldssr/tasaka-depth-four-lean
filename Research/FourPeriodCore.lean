import FourRim

/-! # From a period with zero endpoints to the ordinary pair matrix

Read the coefficient of X^(2j+2) after putting y = -1. Only the
two interior powers contribute to the shifted ordinary period.
-/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
open Polynomial
variable {r : ℕ}

def core (r : ℕ) (f : Slice) (u : Head r) : ℚ :=
  reflectPair (halves f) (u.val+1) (r-u.val+1)

theorem core_form {f : Slice} (h : ∀ i j, f i j = -f j i) (z : f 0 (r+2)=0)
    (x y : ℚ) :
    Period.form (r+2) (halves f) x y =
      ∑ u : Head r, core r f u * (x^(2*(u.val+1)) * y^(2*(r-u.val+1))) := by
  rw [Period.form,← sum_range_reflect _ (r+2+1)]
  simp only [Nat.add_sub_cancel]
  rw [sum_range_succ,sum_range_succ']
  have a : reflectPair (halves f) 0 (r+2) = 0 := by
    rw [reflectPair,halves_eq h,z,zero_div]
  have b : reflectPair (halves f) (r+2) 0 = 0 := by
    rw [reflectPair,halves_eq h,h (r+2) 0,z,neg_zero,zero_div]
  simp only [Nat.sub_self,Nat.sub_zero,a,b,zero_mul,add_zero]
  unfold core Head
  rw [Fin.sum_univ_eq_sum_range (fun i => reflectPair (halves f) (i+1) (r-i+1) *
    (x^(2*(i+1)) * y^(2*(r-i+1))))]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show r+2-(r+2-(i+1))=i+1 by omega,show r+2-(i+1)=r-i+1 by omega]

def cycleLine (r : ℕ) (u : Head r) : ℚ[X] :=
  Polynomial.X^(2*(u.val+1)) + (Polynomial.X+1)^(2*(u.val+1)) * Polynomial.X^(2*(r-u.val+1)) -
    (Polynomial.X+1)^(2*(u.val+1))

theorem cycle_coeff (u v : Head r) :
    (cycleLine r u).coeff (2*(v.val+1)) = pairRows r u v := by
  rw [cycleLine,coeff_sub,coeff_add,coeff_X_pow,coeff_mul_X_pow',
    coeff_X_add_one_pow,coeff_X_add_one_pow,pairRows,Matrix.of_apply,BrownThree.beta]
  have id₁ : (2*(v.val+1)=2*(u.val+1)) ↔ u=v := by rw [Fin.ext_iff]; omega
  have id₃ : (if 2*(r-u.val+1) ≤ 2*(v.val+1) then
      ((2*(u.val+1)).choose (2*(v.val+1)-2*(r-u.val+1)) : ℚ) else 0) =
      (2*(u.val+1)).choose (2*(r-v.val+1)) := by
    split
    next e =>
      rw [show 2*(v.val+1)-2*(r-u.val+1)=2*(u.val+1)-2*(r-v.val+1) by omega,
        Nat.choose_symm (by omega)]
    next e => rw [Nat.choose_eq_zero_of_lt (by omega : 2*(u.val+1)<2*(r-v.val+1)),Nat.cast_zero]
  simp only [id₁,id₃]
  ring

theorem core_mem {f : Slice} (h : ∀ i j, f i j = -f j i)
    (e : ∀ i j, bin (i+1) i * lowerSum f (j+1) i =
      bin (j+1) j * lowerSum f (i+1) j)
    (z : f 0 (r+2)=0) :
    core r f ∈ ker (pairRows r).vecMulLinear := by
  have g : (∑ u : Head r, C (core r f u) * cycleLine r u) = (0 : ℚ[X]) := by
    apply Polynomial.funext
    intro x
    have t := Period.period (shift_sym e h (r+2)) x (-1)
    rw [sub_neg_eq_add,Period.skew _ _ x (x+1),core_form h z,core_form h z,core_form h z] at t
    have a (j : ℕ) : (-1:ℚ)^(2*j) = 1 := by rw [pow_mul,neg_sq,one_pow,one_pow]
    simp only [a,mul_one] at t
    simp only [mul_add] at t
    rw [eval_finsetSum,eval_zero]
    simp only [cycleLine,eval_mul,eval_C,eval_sub,eval_add,eval_X,eval_pow,eval_one,
      mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
    linarith
  rw [mem_ker]
  funext v
  have a := congrArg (fun p : ℚ[X] => p.coeff (2*(v.val+1))) g
  change (∑ u, core r f u * pairRows r u v) = 0
  simpa only [finsetSum_coeff,coeff_C_mul,cycle_coeff,coeff_zero] using a

#print axioms TasakaFour.Column.Recovery.core_mem


end
end TasakaFour.Column.Recovery
