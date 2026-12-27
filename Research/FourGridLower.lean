import FourThirdPrice

/-! # A uniform lower bound on the grid dimension -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {A B C D k m r : ℕ}

theorem grid_card (n : ℕ) :
    Fintype.card (Grid n) =
    ∑ i ∈ Finset.range (n+1), periodsAt i * width (n-i) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod,Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun i => periodsAt i * width (n-i)) _

private theorem one (s t : ℕ) :
    s*t ≤ 36*(periodsAt s*width t)+3*s+4*t := by
  have a : s ≤ 6*periodsAt s+4 := by rw [period_formula]; omega
  have b : t ≤ 6*width t+3 := by unfold width; split <;> omega
  rcases le_total (6*periodsAt s) s with u|u
  · nlinarith only [Nat.mul_le_mul_right t a,Nat.mul_le_mul_left (periodsAt s) b,u]
  nlinarith only [Nat.mul_le_mul_left s b,Nat.mul_le_mul_right (width t) u,Nat.zero_le t]

private theorem partial_grid (n k : ℕ) (h : k≤n+1) :
    3*n*k^2+6*k^2 ≤ 216*(∑ i ∈ Finset.range k, periodsAt i * width (n-i))+
      27*n*k+2*k^3+4*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have t := one k (n-k)
    have e : n-k+k=n := by omega
    nlinarith only [ih (by omega),t,e,congrArg (fun x => x*k) e]

theorem grid_lower (n : ℕ) :
    n^3 ≤ 216*Fintype.card (Grid n)+21*n^2+22*n := by
  rw [grid_card]
  nlinarith only [partial_grid n (n+1) le_rfl]

theorem tests_fit_large (hn : 116≤n) : priceAt 3 n + priceAt 9 n + 1 ≤ Fintype.card (Grid n) := by
  obtain ⟨v,rfl⟩ : ∃ v, n=v+116 := ⟨n-116,by omega⟩
  nlinarith only [third_price (v+116),upper_price (v+116),grid_lower (v+116),
    Nat.zero_le v,Nat.zero_le (v^2),Nat.zero_le (v^3)]

#print axioms TasakaFour.Column.Curvature.grid_lower
#print axioms TasakaFour.Column.Curvature.tests_fit_large
end
end TasakaFour.Column.Curvature
