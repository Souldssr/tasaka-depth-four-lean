import FourJetClear
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! # The powers of three at the middle pair -/
namespace TasakaFour.Column.Jet
noncomputable section
open Finset Curvature FaceConditions
variable {s n m r : ℕ} {f g : Slice} {a b c d : ℚ}
variable {u v : ℕ → ℚ}

theorem product_factor (r : ℕ) :
    (2*r+3).factorial = 3 * (2^(r+1)*(r+1)) * product r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [show 2*(r+1)+3=2*r+3+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ,ih,
      product,mult,pow_succ]
    ring

theorem product_valuation (r : ℕ) : padicValNat 3 (product r) ≤ r := by
  have z := sub_one_mul_padicValNat_factorial_lt_of_ne_zero 3
    (by omega : 2*r+3 ≠ 0)
  rw [product_factor,padicValNat.mul (by positivity) (product_pos _).ne',
    padicValNat.mul (by decide) (by positivity),padicValNat_self] at z
  omega

theorem center_valuation (i j : ℕ) (h : j=i+1 ∨ j=i+2) :
    padicValNat 3 (4^j-4^i) = 1 := by
  have w : padicValNat 3 4 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  rcases h with rfl|rfl
  · rw [show 4^(i+1)-4^i=4^i*3 by rw [pow_succ]; omega,
      padicValNat.mul (by positivity) (by decide),padicValNat.pow,w,padicValNat_self]
    omega
  rw [show 4^(i+2)-4^i=4^i*(3*5) by rw [pow_add]; norm_num; omega,
    padicValNat.mul (by positivity) (by decide),padicValNat.pow,w,
    padicValNat.mul (by decide) (by decide),padicValNat_self,
    padicValNat.eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 5)]
  omega

theorem Reflection.divides (p : Initial s (adjusted s u c) c) (w : Reflection s u c)
    (nc : c ≠ 0) (i j : ℕ) (hi : 0 < i) (lt : i < j) (e : i+j=s+1) :
    3^(2*i) ∣ product j * (4^j-4^i) := by
  have a := p.clear (r:=j) (n:=i) (by omega) (by omega)
  obtain ⟨z,hz⟩ := (a i lt.le).sub (a j le_rfl)
  rw [← mul_sub,sub_sub_sub_cancel_right,w.center i j hi (by omega) e] at hz
  have q : (4:ℕ)^i ≤ 4^j := Nat.pow_le_pow_right (by decide) lt.le
  have d : (↑(product j * (4^j-4^i)) : ℚ) = ↑(3^(2*i) : ℕ) * z := by
    rw [Nat.cast_mul,Nat.cast_sub q]
    push_cast
    apply mul_left_cancel₀ nc
    rw [pow_mul,show (3:ℚ)^2 = 9 by norm_num]
    linear_combination hz
  have l : ((↑(product j * (4^j-4^i)) : ℤ) : ℚ) = ↑(↑(3^(2*i) : ℕ) * z : ℤ) := by
    rw [Int.cast_natCast,Int.cast_mul,Int.cast_natCast,d]
  exact Int.natCast_dvd_natCast.mp ⟨z,Int.cast_injective (α:=ℚ) l⟩

theorem Reflection.cancel (p : Initial s (adjusted s u c) c) (w : Reflection s u c)
    (hs : 8 ≤ s) : c = 0 := by
  by_contra nc
  let i := s/2
  let j := s+1-i
  have h : j=i+1 ∨ j=i+2 := by unfold j i; omega
  have v := w.divides p nc i j (by unfold i; omega) (by omega) (by unfold j i; omega)
  have l : 0 < 4^j-4^i := Nat.sub_pos_of_lt (pow_lt_pow_right₀ (by decide : 1 < (4:ℕ)) (by omega))
  rw [padicValNat_dvd_iff_le (mul_pos (product_pos _) l).ne',
    padicValNat.mul (product_pos _).ne' l.ne',center_valuation _ _ h] at v
  have y := product_valuation j
  unfold j i at *
  omega

#print axioms TasakaFour.Column.Jet.product_valuation
#print axioms TasakaFour.Column.Jet.Reflection.cancel
end
end TasakaFour.Column.Jet
