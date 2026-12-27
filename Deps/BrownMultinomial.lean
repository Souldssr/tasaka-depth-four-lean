import BrownOrbit
import BrownHom

/- Coefficients of powers of linear forms. All scalar multiples of our
   complex-valued functions are by rational numbers. -/
namespace BrownThree
noncomputable section
open Finset
variable {d : ℕ}

def plainMap (d : ℕ) : Coeff d →ₗ[ℚ] Tri := combine (fun u => plain u.a u.b u.c)
def slot (u : Idx d) : ℕ := u.a + (d+1)*u.b

theorem slot_inj : Function.Injective (@slot d) := by
  intro u v e
  unfold slot at e
  have ua := u.total
  have va := v.total
  have a := congrArg (· % (d+1)) e
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (show u.a < d+1 by omega),
    Nat.mod_eq_of_lt (show v.a < d+1 by omega)] at a
  rw [a] at e
  have b := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d) (Nat.add_left_cancel e)
  apply Idx.ext <;> omega

open Polynomial in
theorem plainMap_inj : Function.Injective (plainMap d) := by
  suffices ∀ r : Coeff d, plainMap d r = 0 → r = 0 by
    intro r s h
    exact sub_eq_zero.mp (this (r-s) (by rw [map_sub,h,sub_self]))
  intro r h
  have hp : (∑ u, C (r u : ℂ) * X^(slot u) : ℂ[X]) = 0 := by
    apply Polynomial.funext
    intro t
    have hh := congrFun (congrFun (congrFun h t) (t^(d+1))) 1
    simp only [plainMap,combine_eval,plain,Pi.zero_apply,one_pow,mul_one] at hh
    simpa only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_zero,slot,pow_add,
      pow_mul t (d+1)] using hh
  funext u
  have e := congrArg (fun p : ℂ[X] => p.coeff (slot u)) hp
  simp only [finsetSum_coeff,coeff_C_mul_X_pow,slot_inj.eq_iff,coeff_zero,
    sum_ite_eq,mem_univ,ite_true] at e
  exact_mod_cast e

def radical (d : ℕ) (x y z : ℚ) : Tri := fun a b c =>
  ((x : ℂ)*a + ((y : ℂ)*b + (z : ℂ)*c))^d

def multi (u : Idx d) : ℚ := (d.choose u.a : ℚ) * ((d-u.a).choose u.b : ℚ)
def expCoeffs (d : ℕ) (x y z : ℚ) : Coeff d := fun u =>
  multi u * (x^u.a * (y^u.b * z^u.c))

theorem multi_ne (u : Idx d) : multi u ≠ 0 := by
  have := u.total
  have a := Nat.choose_pos (show u.a ≤ d by omega)
  have b := Nat.choose_pos (show u.b ≤ d-u.a by omega)
  unfold multi
  positivity

theorem sum_triples (d : ℕ) (f : ℕ → ℕ → ℕ → ℂ) :
    (∑ u : Idx d, f u.a u.b u.c) =
      ∑ a ∈ range (d+1), ∑ b ∈ range (d-a+1), f a b (d-a-b) := by
  calc
    _ = ∑ u : Idx d, ∑ a ∈ range (d+1), if u.a=a then f u.a u.b u.c else 0 := by
      apply sum_congr rfl
      intro u _
      simp only [sum_ite_eq,mem_range,ite_eq_left (show u.a < d+1 by have := u.total; omega)]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      rw [mem_range] at ha
      simpa only [zero_add] using sum_first a 0 (d-a) (show a+0+(d-a)=d by omega) f

theorem radical_eq (d : ℕ) (x y z : ℚ) :
    radical d x y z = plainMap d (expCoeffs d x y z) := by
  funext a b c
  rw [radical,plainMap,combine_eval,add_pow]
  unfold expCoeffs multi plain
  simp only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_pow]
  rw [sum_triples d (fun i j k => (d.choose i : ℂ) * (((d-i).choose j : ℂ)) *
    ((x : ℂ)^i * ((y : ℂ)^j * (z : ℂ)^k)) * (a^i * (b^j*c^k)))]
  apply sum_congr rfl
  intro i _
  rw [add_pow,mul_sum,sum_mul]
  apply sum_congr rfl
  intro j _
  simp only [mul_pow]
  ring

theorem plainMap_sum (r : Coeff d) :
    plainMap d r = ∑ u : Idx d, r u • plain u.a u.b u.c := by
  funext a b c
  simp only [plainMap,combine_eval,Finset.sum_apply,Pi.smul_apply,Rat.smul_def]

end
end BrownThree
