import BrownCount
import Mathlib.RingTheory.PowerSeries.Inverse

/- The two rational generating series, computed from recurrences.
   These are formal series over ℚ, with no analytic convergence condition. -/
namespace BrownThree
noncomputable section
open PowerSeries

def evenSeq (f : ℕ → ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => if n%2=0 then (f (n/2) : ℚ) else 0

theorem evenSeq_coeff (f : ℕ → ℕ) (n : ℕ) :
    coeff n (evenSeq f) = if n%2=0 then (f (n/2) : ℚ) else 0 := coeff_mk _ _

theorem evenSeq_add (f g : ℕ → ℕ) :
    evenSeq (fun n => f n + g n) = evenSeq f + evenSeq g := by
  apply PowerSeries.ext
  intro n
  rw [map_add,evenSeq_coeff,evenSeq_coeff,evenSeq_coeff]
  split <;> simp

theorem evenSeq_shift (k : ℕ) (f : ℕ → ℕ) :
    evenSeq (fun n => if k ≤ n then f (n-k) else 0) = X^(2*k) * evenSeq f := by
  apply PowerSeries.ext
  intro n
  rw [evenSeq_coeff,coeff_X_pow_mul',evenSeq_coeff]
  by_cases h : 2*k ≤ n
  · rw [ite_eq_left h,ite_eq_left (show k ≤ n/2 by omega),
      show (n-2*k)/2=n/2-k by omega,show (n-2*k)%2=n%2 by omega]
  · rw [ite_eq_right h,ite_eq_right (show ¬ k ≤ n/2 by omega),Nat.cast_zero,ite_self]

theorem evenSeq_rec (k : ℕ) (hk : 0 < k) (f g : ℕ → ℕ)
    (base : ∀ n < k, f n = g n)
    (step : ∀ n, f (n+k) = g (n+k) + f n) :
    evenSeq f = evenSeq g * (1 - X^(2*k))⁻¹ := by
  have e : f = (fun n => g n + if k ≤ n then f (n-k) else 0) := by
    funext n
    split
    · simpa only [Nat.sub_add_cancel (by omega : k ≤ n)] using step (n-k)
    · rw [add_zero,base n (by omega)]
  have a : evenSeq f = evenSeq g + X^(2*k) * evenSeq f := by
    rw [← evenSeq_shift,← evenSeq_add]
    exact congrArg evenSeq e
  have b : evenSeq f * (1-X^(2*k)) = evenSeq g := by
    rw [mul_sub,mul_one,mul_comm (evenSeq f),sub_eq_iff_eq_add]
    exact a
  have c : constantCoeff (1-X^(2*k) : ℚ⟦X⟧) ≠ 0 := by
    rw [map_sub,map_one,map_pow,constantCoeff_X,zero_pow (by omega : 2*k ≠ 0),sub_zero]
    exact one_ne_zero
  rw [← b,mul_assoc,PowerSeries.mul_inv_cancel _ c,mul_one]

theorem evenSeq_unit : evenSeq (fun n => if n=0 then 1 else 0) = 1 := by
  apply PowerSeries.ext
  intro n
  rw [evenSeq_coeff,coeff_one]
  split_ifs <;> norm_num <;> omega

theorem evenSeq_ones : evenSeq (fun _ => 1) = (1 - X^2)⁻¹ := by
  rw [evenSeq_rec 1 (by decide) _ (fun n => if n=0 then 1 else 0)
    (by intro n hn; have : n=0 := (by omega); subst n; rfl)
    (by intro n; simp),evenSeq_unit,one_mul]

theorem evenSeq_pairs : evenSeq (fun n => n+1) = ((1-X^2)⁻¹)^2 := by
  rw [evenSeq_rec 1 (by decide) _ (fun _ => 1) (by intro n hn; omega)
    (by intro n; omega),evenSeq_ones]
  ring

theorem evenSeq_triples :
    evenSeq (fun n => (n+2).choose 2) = ((1-X^2)⁻¹)^3 := by
  rw [evenSeq_rec 1 (by decide) _ (fun n => n+1)
    (by intro n hn; have : n=0 := (by omega); subst n; decide)
    (by
      intro n
      change (n+2+1).choose 2 = n+2 + (n+2).choose 2
      rw [Nat.choose_succ_succ,Nat.choose_one_right]),evenSeq_pairs]
  ring

theorem evenSeq_halves :
    evenSeq (fun n => n/2+1) = (1-X^2)⁻¹ * (1-X^4)⁻¹ := by
  rw [evenSeq_rec 2 (by decide) _ (fun _ => 1)
    (by intro n hn; omega) (by intro n; omega),evenSeq_ones]

theorem evenSeq_sym :
    evenSeq countSym = (1-X^2)⁻¹ * (1-X^4)⁻¹ * (1-X^6)⁻¹ := by
  have b : ∀ n < 3, countSym n = n/2+1 := by
    intro n hn
    have : n=0 ∨ n=1 ∨ n=2 := by omega
    rcases this with rfl|rfl|rfl <;> decide
  rw [evenSeq_rec 3 (by decide) _ (fun n => n/2+1) b
    (by intro n; rw [countSym_shift,add_comm]),evenSeq_halves]

theorem evenSeq_OS : evenSeq countOS =
    X^6 * ((1-X^2)⁻¹ * (1-X^4)⁻¹ * (1-X^6)⁻¹) := by
  have e : countOS = fun n => if 3 ≤ n then countSym (n-3) else 0 := by
    funext n
    match n with
    | 0 | 1 | 2 => decide
    | n+3 => rw [countOS_shift,ite_eq_left (by omega : 3 ≤ n+3),Nat.add_sub_cancel]
  rw [e,evenSeq_shift,evenSeq_sym]

end
end BrownThree
