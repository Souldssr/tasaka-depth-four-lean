import FourStatement
import Mathlib.Tactic.Ring

/-!
# Reading a coefficient of a single insertion directly

If the other monomial lacks variable i then its product with
(X i - X j)^m can contribute to a target exponent d only at the
term t = d i in the binomial theorem. At even exponents the sign is +.
-/
namespace TasakaSpec
noncomputable section
open MvPolynomial Finset
abbrev Exp := Fin 4 →₀ ℕ

theorem ext₄ (u v : Exp) : u = v ↔
    u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 ∧ u 3 = v 3 := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,rfl,rfl⟩
  · rintro ⟨a,b,c,d⟩
    apply Finsupp.ext
    intro i
    fin_cases i
    · exact a
    · exact b
    · exact c
    · exact d

private theorem term (i j : Fin 4) (m t : ℕ) (b : Exp) :
    (-1:Poly)^(t+m) * X i^t * X j^(m-t) * (m.choose t : Poly) * monomial b 1 =
    C ((-1:ℚ)^(t+m) * (m.choose t:ℚ)) *
      monomial (Finsupp.single i t + Finsupp.single j (m-t) + b) 1 := by
  have e : (monomial (Finsupp.single i t + Finsupp.single j (m-t) + b) 1 : Poly) =
      X i^t * X j^(m-t) * monomial b 1 := by
    rw [X_pow_eq_monomial,X_pow_eq_monomial,monomial_mul_monomial,monomial_mul_monomial,one_mul,one_mul]
  rw [e,map_mul,map_pow,map_natCast,map_neg,map_one (C : ℚ →+* Poly)]
  ring

theorem chord (i j : Fin 4) (m : ℕ) (b d : Exp) (P : Prop) [Decidable P]
    (hm : Even m) (hd : Even (d i))
    (e : ∀ t : ℕ, t ≤ m →
      (Finsupp.single i t + Finsupp.single j (m-t) + b = d ↔ P ∧ t = d i)) :
    ((X i - X j)^m * monomial b (1:ℚ)).coeff d =
    if P then (m.choose (d i) : ℚ) else 0 := by
  rw [sub_pow,sum_mul,coeff_sum]
  simp only [term,coeff_C_mul,coeff_monomial]
  rw [sum_eq_single (d i)]
  · by_cases h : d i ≤ m
    · simp only [e _ h,and_true,(hd.add hm).neg_one_pow,one_mul,mul_ite,mul_one,mul_zero]
    · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]
  · intro t ht ne
    simp only [e t (Nat.le_of_lt_succ (mem_range.mp ht)),ne,and_false,ite_false,mul_zero]
  · intro h
    have lt : m < d i := by simpa [mem_range] using h
    simp [Nat.choose_eq_zero_of_lt lt]

end
end TasakaSpec
