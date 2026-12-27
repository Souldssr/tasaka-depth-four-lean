import BrownOrbit
import BrownRoots

/- A degree bound and the six-point orbits give a small detecting set. -/
namespace BrownThree
noncomputable section
open Polynomial Finset
variable {k : ℕ} {g : Bi}

structure Alternates (k : ℕ) (g : Bi) : Prop where
  swap : ∀ x y, g y x = -g x y
  flip : ∀ x y, g (y-x) y = -g x y
  scale : ∀ a x y, g (a*x) (a*y) = a^(2*k) * g x y
  degree : ∃ p : ℂ[X], p.natDegree ≤ 2*k ∧ ∀ x, p.eval x = g x 1

theorem Alternates.detect (h : Alternates k g)
    (ht : ∀ i : Fin (k/3), g (↑((i.val : ℚ)+3)) 1 = 0) : g = 0 := by
  let P : ℚ → Prop := fun x => g (x : ℂ) 1 = 0
  have p1 : P 1 := by
    unfold P
    rw [Rat.cast_one]
    linear_combination h.swap 1 1 / 2
  have ph : P (1/2) := by
    unfold P
    have t := h.flip (1/2) 1
    rw [show (1:ℂ)-1/2=1/2 by ring] at t
    rw [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    linear_combination t/2
  have pr (x : ℚ) (hx : P x) : P (1-x) := by
    unfold P at hx ⊢
    rw [Rat.cast_sub,Rat.cast_one,h.flip,hx,neg_zero]
  have pi' (x : ℚ) (hx : 0 < x) (t : P x) : P x⁻¹ := by
    unfold P at t ⊢
    have e : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have u := h.scale (x : ℂ)⁻¹ 1 (x : ℂ)
    rw [mul_one,inv_mul_cancel₀ e,h.swap (x : ℂ) 1,t,neg_zero,mul_zero] at u
    rwa [Rat.cast_inv]
  obtain ⟨s,hs,hp⟩ := six_roots (k/3) P p1 ph pr pi' ht
  obtain ⟨p,deg,ep⟩ := h.degree
  have e : p = 0 := by
    apply p.eq_zero_of_natDegree_lt_card_of_eval_eq_zero'
      (s.image (Rat.cast : ℚ → ℂ))
    · intro x hx
      obtain ⟨t,ht',rfl⟩ := mem_image.mp hx
      rw [ep]
      exact hp t ht'
    · rw [card_image_of_injective _ Rat.cast_injective,hs]
      omega
  have a (x y : ℂ) (hy : y ≠ 0) : g x y = 0 := by
    have t := h.scale y (x/y) 1
    rw [mul_div_cancel₀ x hy,mul_one,← ep,e,eval_zero,mul_zero] at t
    exact t
  funext x y
  change g x y = 0
  by_cases hy : y=0
  · subst y
    by_cases hx : x=0
    · subst x
      linear_combination h.swap 0 0 / 2
    rw [h.swap,a 0 x hx,neg_zero]
  exact a x y hy

def twoPoly (i j : ℕ) : ℂ[X] :=
  X^(2*(i+1)) + (X-1)^(2*(i+1)) * (X^(2*(j+1))-1)

theorem twoPoly_degree (i j k : ℕ) (h : i+j+2=k) : (twoPoly i j).natDegree ≤ 2*k := by
  unfold twoPoly
  apply le_trans (natDegree_add_le _ _)
  apply max_le
  · rw [natDegree_pow,natDegree_X,mul_one]
    omega
  · apply le_trans natDegree_mul_le
    have ht : (X - 1 : ℂ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℂ)
    rw [natDegree_pow,ht,mul_one]
    have hn := natDegree_sub_le (X^(2*(j+1)) : ℂ[X]) 1
    rw [natDegree_pow,natDegree_X,natDegree_one] at hn
    omega

theorem twoPoly_eval (i j : ℕ) (x : ℂ) : (twoPoly i j).eval x = two i j x 1 := by
  simp only [twoPoly,two,powE,eval_add,eval_sub,eval_pow,eval_one,eval_X,eval_mul,
    one_pow,mul_one]

theorem two_scale (i j k : ℕ) (h : i+j+2=k) (a x y : ℂ) :
    two i j (a*x) (a*y) = a^(2*k) * two i j x y := by
  unfold two powE
  rw [← mul_sub a x y,show 2*k=2*(i+1)+2*(j+1) by omega,pow_add]
  simp only [mul_pow]
  ring

theorem alternating_ihara (i j k : ℕ) (h : i+j+2=k) : Alternates k (iharaTwo i j) := by
  constructor
  · intro x y
    have s := sym_two i j x y
    have t := sym_two j i x y
    unfold sym2 at s t
    unfold iharaTwo
    linear_combination s - t
  · exact ihara_swap i j
  · intro a x y
    unfold iharaTwo
    rw [two_scale i j k h,two_scale j i k (by omega),mul_sub]
  · refine ⟨twoPoly i j - twoPoly j i,?_,fun x => ?_⟩
    · exact (natDegree_sub_le _ _).trans (max_le (twoPoly_degree i j k h)
        (twoPoly_degree j i k (by omega)))
    · rw [eval_sub,twoPoly_eval,twoPoly_eval,iharaTwo]

end
end BrownThree
