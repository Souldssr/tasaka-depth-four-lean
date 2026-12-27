import FourSumPoly
import FourGridRecover
import FourBand

/-! # Recovering the first two moments of two coupled slices -/
namespace TasakaFour.Column.SumGrid
noncomputable section
open Finset Moments
variable {m : ℕ}

def momentRow (m : ℕ) (g : ℕ → Slice) (k u : ℕ) :=
  pair (2*m-3-k-u) (2*m-3-k) (g k) / scale (2*m-3-k-u)

theorem poly_scaled (hm : 10 ≤ m) (i j k : ℕ)
    (hi : i ≤ m) (hj : j ≤ m) (hl : i < j) (ht : i+j=2*m-3-k)
    (hu : k ≤ 3) :
    ∑ u ∈ range 4, coeff ((m:ℚ)-10) k u *
      (BrownThree.beta (2*m-3-k-u) i j / scale (2*m-3-k-u)) = 0 := by
  have f := row_zero ((m:ℚ)-10) k (m-i) hu (by omega) (by omega)
  have e₁ : (m:ℚ)-10+11-((m-i:ℕ):ℚ) = i+1 := by
    rw [Nat.cast_sub hi]
    ring
  have e₂ : (m:ℚ)-10+11-k-3+((m-i:ℕ):ℚ) = j+1 := by
    have a : (i:ℚ)+j+3+k=2*m := by exact_mod_cast (show i+j+3+k=2*m by omega)
    rw [Nat.cast_sub hi]
    linear_combination -a
  simp only [row,term,e₁,e₂] at f
  calc
    _ = (∑ u ∈ range 4, coeff ((m:ℚ)-10) k u *
        (fall (2*((i:ℚ)+1)) (2*u+2) - fall (2*((j:ℚ)+1)) (2*u+2))) /
        (scale i * scale j) := by
      rw [sum_div]
      apply sum_congr rfl
      intro u hv
      have := mem_range.mp hv
      rw [beta_scale _ u _ _ (by omega)]
      ring
    _ = 0 := by rw [f,zero_div]

theorem row_relation (hm : 10 ≤ m) (g : ℕ → Slice) (hb : Grid.Bounded m g)
    (k : ℕ) (hu : k ≤ 3) :
    ∑ u ∈ range 4, coeff ((m:ℚ)-10) k u * momentRow m g k u = 0 := by
  simp only [momentRow,pair_skew,sum_div,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  have hl := (mem_filter.mp hi).2
  let j := 2*m-3-k-i
  by_cases h : g k i j = g k j i
  · unfold j at h
    simp only [h,sub_self,mul_zero,zero_div,sum_const_zero]
  have e := hb k i j h
  have p := poly_scaled hm i j k e.1 e.2 hl (by unfold j; omega) hu
  refine Eq.trans ?_ (show (∑ u ∈ range 4, coeff ((m:ℚ)-10) k u *
    (BrownThree.beta (2*m-3-k-u) i j / scale (2*m-3-k-u))) * (g k i j - g k j i) = 0
    by rw [p,zero_mul])
  rw [sum_mul]
  apply sum_congr rfl
  intro u _
  unfold j
  ring

theorem detect {x : ℚ} (hx : 0 ≤ x) (U : ℕ → ℕ → ℚ)
    (sym : ∀ k u, k ≤ 3 → u ≤ 3 → U k u + U u k = 0)
    (z : ∀ k, k ≤ 3 → ∑ u ∈ range 4, coeff x k u * U k u = 0) :
    U 0 0 = 0 ∧ U 0 1 = 0 := by
  have e (i : ℕ) (hi : i ≤ 3) : U i i = 0 := by linarith [sym i i hi hi]
  refine ⟨e _ (by decide),?_⟩
  have h : (coeff x 0 1 - coeff x 1 0) * U 0 1 = 0 := by
    have t : ∀ k u, k ≤ 3 → u ≤ 3 → U k u = -U u k :=
      fun i j hi hj => eq_neg_of_add_eq_zero_left (sym i j hi hj)
    have y k (hk : k ≤ 3) := z k hk
    have eq := congrArg₂ (· + ·) (congrArg₂ (· + ·) (y 0 (by decide)) (y 1 (by decide)))
      (congrArg₂ (· + ·) (y 2 (by decide)) (y 3 (by decide)))
    simp only [sum_range_succ,sum_range_zero,coeff] at eq
    rw [e 0 (by decide),e 1 (by decide),e 2 (by decide),e 3 (by decide),
      t 1 0 (by decide) (by decide),t 2 0 (by decide) (by decide),t 3 0 (by decide) (by decide),
      t 2 1 (by decide) (by decide),t 3 1 (by decide) (by decide),t 3 2 (by decide) (by decide)] at eq
    simp only [coeff]
    linear_combination eq
  exact (mul_eq_zero.mp h).resolve_left (positive hx).ne'

def Coupled (m : ℕ) (g h : ℕ → Slice) : Prop :=
  ∀ k u, k ≤ 3 → u ≤ 3 → momentRow m g k u + momentRow m h u k = 0

theorem coupled {g h : ℕ → Slice} (hm : 10 ≤ m) (bg : Grid.Bounded m g) (bh : Grid.Bounded m h)
    (h₀ : ∀ i j, i+j=2*m-3 → g 0 i j = g 0 j i)
    (eq : Coupled m g h) :
    ∀ i j, i+j=2*m-3 → h 0 i j = h 0 j i := by
  let U := fun k u => momentRow m g k u + momentRow m h k u
  have sym (k u : ℕ) (hk : k ≤ 3) (hu : u ≤ 3) : U k u + U u k = 0 := by
    unfold U
    linear_combination eq k u hk hu + eq u k hu hk
  have z (k : ℕ) (hk : k ≤ 3) : ∑ u ∈ range 4, coeff ((m:ℚ)-10) k u * U k u = 0 := by
    simp only [U,mul_add,sum_add_distrib,row_relation hm g bg k hk,
      row_relation hm h bh k hk,zero_add]
  have hx : 0 ≤ (m:ℚ)-10 := sub_nonneg.mpr (by exact_mod_cast hm)
  have e := detect hx U sym z
  have b : Band (h 0) (2*m-3) (m-3) 1 := by
    intro i j hij hi ne
    have := bh 0 i j ne
    omega
  apply b.initial
  intro k hk
  have hk' : U 0 k = 0 := by
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · exact e.1
    exact e.2
  simp only [U,momentRow,Nat.sub_zero,pair_sym h₀,zero_div,zero_add] at hk'
  exact (div_eq_zero_iff.mp hk').resolve_right (scale_ne _)

#print axioms TasakaFour.Column.SumGrid.coupled
end
end TasakaFour.Column.SumGrid
