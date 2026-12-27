import Mathlib.Data.Nat.Choose.Cast
import FourMoments

/-! # A rectangular family of independent columns of binomial differences -/
namespace TasakaFour.Moments
noncomputable section
open Finset BrownThree

private theorem fact (A K X Y : ℕ) (e : A+K=X+Y) :
    (A.choose Y : ℚ) * (X.factorial * (Y.factorial:ℚ)) =
      A.factorial * fall X K := by
  rw [fall_nat]
  by_cases h : K ≤ X
  · rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, Nat.cast_choose ℚ h,
      Nat.cast_choose ℚ (show Y ≤ A by omega), show A-Y=X-K by omega]
    have hy : (Y.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos Y).ne'
    have hk : (K.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos K).ne'
    have hd : ((X-K).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (X-K)).ne'
    field_simp
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : X < K),
      Nat.choose_eq_zero_of_lt (by omega : A < Y)]
    simp

private def e (i : ℕ) : ℕ := 2 * (i+1)
private def f (i : ℕ) : ℚ := (e i).factorial
private theorem f_ne (i : ℕ) : f i ≠ 0 := by
  unfold f
  exact_mod_cast (Nat.factorial_pos (e i)).ne'

private theorem eq_beta (a k i j : ℕ) (h : a+k=i+j) :
    beta a i j * (f i * f j) =
      f a * (fall (e i) (2*k+2) - fall (e j) (2*k+2)) := by
  have h₁ : e a + (2*k+2) = e i + e j := by unfold e; omega
  have h₂ : e a + (2*k+2) = e j + e i := by unfold e; omega
  change ((Nat.choose (e a) (e j) : ℚ) - Nat.choose (e a) (e i)) * _ = _
  rw [sub_mul,mul_sub]
  exact congrArg₂ (· - ·) (fact _ _ _ _ h₁)
    (by rw [mul_comm (f i)]; exact fact _ _ _ _ h₂)

/-- For S fixed, we take any set of pairs (i,S-i) with i strictly smaller.
The first as many rows as there are pairs distinguish all the columns. -/
theorem beta_separate (S : ℕ) (s : Finset ℕ) (w : ℕ → ℚ)
    (small : ∀ i ∈ s, i < S-i) (count : s.card ≤ S)
    (eq : ∀ k < s.card, ∑ i ∈ s, beta (S-k) i (S-i) * w i = 0) :
    ∀ i ∈ s, w i = 0 := by
  let x : ℕ → ℚ := fun i => e i
  let y : ℕ → ℚ := fun i => e (S-i)
  let C : ℚ := 2*S+4
  let z : ℕ → ℚ := fun i => w i / (f i * f (S-i))
  have cp (i) (hi : i ∈ s) : x i + y i = C := by
    have := small i hi
    change (e i : ℚ) + e (S-i) = 2*(S:ℚ)+4
    exact_mod_cast (show e i + e (S-i) = 2*S+4 by unfold e; omega)
  have hp (i) (hi : i ∈ s) : x i < y i := by
    have := small i hi
    change (e i : ℚ) < e (S-i)
    exact_mod_cast (show e i < e (S-i) by unfold e; omega)
  have hi : Set.InjOn (fun i => x i * y i) s := by
    intro i h₁ j h₂ he
    have ht : (x i - x j) * (y i - x j) = 0 := by
      change x i * y i = x j * y j at he
      linear_combination he + x j * (cp j h₂) - x j * (cp i h₁)
    have hne : y i - x j ≠ 0 :=
      ne_of_gt (by linarith [hp i h₁,hp j h₂,cp i h₁,cp j h₂])
    have hh : (e i : ℚ) = e j := sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right hne)
    have ee : e i = e j := by exact_mod_cast hh
    unfold e at ee
    omega
  have bound (k : ℕ) (hk : k < s.card) : 2*(k:ℚ)+1 < C := by
    unfold C
    exact_mod_cast (show 2*k+1 < 2*S+4 by omega)
  have hz (k : ℕ) (hk : k < s.card) : moment s x y z (2*k+2) 0 = 0 := by
    apply (mul_eq_zero.mp (show f (S-k) * moment s x y z (2*k+2) 0 = 0 from ?_)).resolve_left
      (f_ne _)
    rw [moment,mul_sum]
    refine Eq.trans ?_ (eq k hk)
    apply sum_congr rfl
    intro i hi'
    have h := small i hi'
    have hb := eq_beta (S-k) k i (S-i) (by omega)
    simp only [pow_zero,mul_one,z,x,y]
    have hn := mul_ne_zero (f_ne i) (f_ne (S-i))
    rw [show f (S-k) * (w i / (f i * f (S-i)) *
        (fall (e i) (2*k+2) - fall (e (S-i)) (2*k+2))) =
        f (S-k) * (fall (e i) (2*k+2) - fall (e (S-i)) (2*k+2)) *
          (w i / (f i * f (S-i))) by ring, ← hb]
    rw [mul_assoc,mul_div_cancel₀ _ hn]
  intro i hi'
  have hr := separate cp z (fun u hu => (hp u hu).ne) hi bound hz i hi'
  exact (div_eq_zero_iff.mp hr).resolve_right (mul_ne_zero (f_ne _) (f_ne _))

def scale (a : ℕ) : ℚ := ((2*(a+1)).factorial : ℚ)

theorem scale_ne (a : ℕ) : scale a ≠ 0 := f_ne a

theorem beta_scale (a k i j : ℕ) (h : a+k=i+j) :
    beta a i j / scale a =
    (fall (2*((i : ℚ)+1)) (2*k+2) - fall (2*((j : ℚ)+1)) (2*k+2)) / (scale i * scale j) := by
  apply (div_eq_div_iff (scale_ne a) (mul_ne_zero (scale_ne i) (scale_ne j))).mpr
  rw [mul_comm _ (scale a)]
  have h' := eq_beta a k i j h
  simp only [e,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at h'
  exact h'

#print axioms TasakaFour.Moments.beta_separate
#print axioms TasakaFour.Moments.beta_scale
end
end TasakaFour.Moments
