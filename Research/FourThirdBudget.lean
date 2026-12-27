import FourGridLower

/-! # The finite dimensional comparison below the cubic estimate -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {A B C D k m r : ℕ}

private def os (n : ℕ) := (n^2+3)/12
private def row (s : ℕ) := s+os (s-2)

private theorem os_eq (s : ℕ) : countOS s = os s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases e : s<6
    · interval_cases s <;> decide
    obtain ⟨x,rfl⟩ : ∃ x, s=x+6 := ⟨s-6,by omega⟩
    rw [step_six,ih x (by omega)]
    unfold os
    rw [show (x+6)^2+3=x^2+3+12*(x+3) by ring]
    omega


private def cost (a n : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => cost a n r + row (depth a n r)

private def slots (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => slots n r + ((r+3*(r%2))/6)*width (n-r)

private theorem cost_eq (a n r : ℕ) :
    (∑ i ∈ Finset.range r, rowSize (depth a n i)) = cost a n r := by
  induction r with
  | zero => simp [cost]
  | succ r ih => rw [sum_range_succ,ih,cost,row_formula,os_eq]; rfl

private theorem slots_eq (n r : ℕ) :
    (∑ i ∈ Finset.range r, periodsAt i * width (n-i)) = slots n r := by
  induction r with
  | zero => simp [slots]
  | succ r ih => rw [sum_range_succ,ih,slots,period_formula]

set_option maxHeartbeats 5000000 in
private theorem small (hn : 48 ≤ n) (lt : n < 116) :
    cost 3 n n + cost 9 n n + 2 ≤ slots n (n+1) := by
  interval_cases n <;> decide +kernel

theorem marked_fit (hn : 48≤n) : priceAt 3 n + priceAt 9 n + 2 ≤ Fintype.card (Grid n) := by
  rcases lt_or_ge n 116 with h|h
  · rw [priceAt,priceAt,cost_eq,cost_eq,grid_card,slots_eq]
    exact small hn h
  obtain ⟨v,rfl⟩ : ∃ v, n=v+116 := ⟨n-116,by omega⟩
  nlinarith only [third_price (v+116),upper_price (v+116),grid_lower (v+116),
    Nat.zero_le v,Nat.zero_le (v^2),Nat.zero_le (v^3)]

theorem tests_fit (hn : 48≤n) : priceAt 3 n + priceAt 9 n + 1 ≤ Fintype.card (Grid n) :=
  (Nat.le_succ _).trans (marked_fit hn)

theorem tests_pack (hn : 48≤n) :
    ∃ l : ((Tests 3 n × Tests 9 n) × ℚ) →ₗ[ℚ] (Grid n → ℚ), Function.Injective l := by
  apply finrank_le_iff_exists_linearMap.mp
  rw [finrank_prod,finrank_prod,tests_dim,tests_dim,finrank_self,finrank_pi]
  exact tests_fit hn

#print axioms TasakaFour.Column.Curvature.tests_fit
#print axioms TasakaFour.Column.Curvature.tests_pack
end
end TasakaFour.Column.Curvature
