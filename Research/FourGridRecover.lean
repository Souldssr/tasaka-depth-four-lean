import FourGridPoly
import FourColumnEq

/-! # Recovering the first two moments of two coupled slices -/
namespace TasakaFour.Column.Grid
noncomputable section
open Finset Moments
variable {m : ℕ}

def momentRow (m : ℕ) (g : ℕ → Slice) (k u : ℕ) :=
  pair (2*m-2-k-u) (2*m-2-k) (g k) / scale (2*m-2-k-u)

def Bounded (m : ℕ) (g : ℕ → Slice) : Prop :=
  ∀ k i j, g k i j ≠ g k j i → i ≤ m ∧ j ≤ m

theorem poly_scaled (hm : 10 ≤ m) (i j k : ℕ)
    (hi : i ≤ m) (hj : j ≤ m) (hl : i < j) (ht : i+j=2*m-2-k)
    (hk : 1 ≤ k) (hu : k ≤ 4) :
    ∑ u ∈ range 5, coeff ((m:ℚ)-10) k u *
      (BrownThree.beta (2*m-2-k-u) i j / scale (2*m-2-k-u)) = 0 := by
  have f := row_zero ((m:ℚ)-10) k (m-i) hk hu (by omega) (by omega)
  have e₁ : (m:ℚ)-10+11-((m-i:ℕ):ℚ) = i+1 := by
    rw [Nat.cast_sub hi]
    ring
  have e₂ : (m:ℚ)-10+11-k-2+((m-i:ℕ):ℚ) = j+1 := by
    have a : (i:ℚ)+j+2+k=2*m := by exact_mod_cast (show i+j+2+k=2*m by omega)
    rw [Nat.cast_sub hi]
    linear_combination -a
  simp only [row,term,e₁,e₂] at f
  calc
    _ = (∑ u ∈ range 5, coeff ((m:ℚ)-10) k u *
        (fall (2*((i:ℚ)+1)) (2*u+2) - fall (2*((j:ℚ)+1)) (2*u+2))) /
        (scale i * scale j) := by
      rw [sum_div]
      apply sum_congr rfl
      intro u hv
      have := mem_range.mp hv
      rw [beta_scale _ u _ _ (by omega)]
      ring
    _ = 0 := by rw [f,zero_div]

theorem row_relation (hm : 10 ≤ m) (g : ℕ → Slice) (hb : Bounded m g)
    (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 4) :
    ∑ u ∈ range 5, coeff ((m:ℚ)-10) k u * momentRow m g k u = 0 := by
  simp only [momentRow,pair_skew,sum_div,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  have hl := (mem_filter.mp hi).2
  let j := 2*m-2-k-i
  by_cases h : g k i j = g k j i
  · unfold j at h
    simp only [h,sub_self,mul_zero,zero_div,sum_const_zero]
  have e := hb k i j h
  have p := poly_scaled hm i j k e.1 e.2 hl (by unfold j; omega) hk hu
  refine Eq.trans ?_ (show (∑ u ∈ range 5, coeff ((m:ℚ)-10) k u *
    (BrownThree.beta (2*m-2-k-u) i j / scale (2*m-2-k-u))) * (g k i j - g k j i) = 0
    by rw [p,zero_mul])
  rw [sum_mul]
  apply sum_congr rfl
  intro u _
  unfold j
  ring

theorem detect {x : ℚ} (hx : 0 ≤ x) (U : ℕ → ℕ → ℚ)
    (sym : ∀ k u, k ≤ 4 → u ≤ 4 → U k u = U u k)
    (z : ∀ k, k ≤ 4 → ∑ u ∈ range 5, coeff x k u * U k u = 0) :
    U 1 1 = 0 := by
  have eq : (∑ k ∈ range 5, ∑ u ∈ range 5, coeff x k u * U k u) = 0 :=
    sum_eq_zero (fun k hk => z k (by have := mem_range.mp hk; omega))
  have eq' := eq
  rw [sum_comm] at eq'
  have e := congrArg₂ (· + ·) eq eq'
  rw [← sum_add_distrib,add_zero] at e
  have h : (2:ℚ) * coeff x 1 1 * U 1 1 = 0 := by
    refine Eq.trans ?_ e
    symm
    rw [sum_eq_single_of_mem 1 (by decide)]
    · rw [← sum_add_distrib,sum_eq_single_of_mem 1 (by decide)]
      · ring
      · intro u hu hne
        have := mem_range.mp hu
        rw [skew x 1 u (by omega) (by omega) (Or.inr hne),sym 1 u (by omega) (by omega)]
        ring
    · intro k hk hne
      rw [← sum_add_distrib]
      apply sum_eq_zero
      intro u hu
      have := mem_range.mp hk
      have := mem_range.mp hu
      rw [skew x k u (by omega) (by omega) (Or.inl hne),sym k u (by omega) (by omega)]
      ring
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) (positive hx).ne')

#print axioms TasakaFour.Column.Grid.row_relation
#print axioms TasakaFour.Column.Grid.detect
end
end TasakaFour.Column.Grid
