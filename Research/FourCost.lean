import FourRank

/-! # Uniform bounds for the number of period conditions -/
namespace TasakaFour.Column
open Finset BrownThree

private theorem count_line (n b : ℕ) :
    (∑ c ∈ range (n+1), if 2*b+3*c+3 ≤ n then 1 else 0) = (n-2*b)/3 := by
  rw [sum_boole]
  have e : (range (n+1)).filter (fun c => 2*b+3*c+3 ≤ n) = range ((n-2*b)/3) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [e,card_range,Nat.cast_id]

theorem step_six (n : ℕ) : countOS (n+6) = countOS n + n + 3 := by
  simp only [countOS,count_line]
  rw [show n+6+1 = 3+(n+4) by omega,sum_range_add]
  have e : (∑ b ∈ range (n+4), (n+6-2*(3+b))/3) =
      ∑ b ∈ range (n+1), (n-2*b)/3 := by
    rw [show n+4=n+1+3 by omega,sum_range_add]
    have z : (∑ i ∈ range 3, (n+6-2*(3+(n+1+i)))/3) = 0 := by
      apply sum_eq_zero
      intro i _
      omega
    rw [z,add_zero]
    apply sum_congr rfl
    intro b _
    omega
  rw [e]
  simp only [sum_range_succ,sum_range_zero]
  omega

theorem oos_succ (n : ℕ) : countOOS (n+1) = countOS (n+1) + countOOS n := by
  unfold countOOS Head
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,Nat.sub_zero,Fin.val_succ,Nat.succ_sub_succ_eq_sub]

theorem oos_six (n : ℕ) :
    2*countOOS (n+6) = 2*countOOS n + n*n+7*n+14 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+6=n+6+1 by omega,oos_succ (n+6),oos_succ n,
      show n+6+1=n+1+6 by omega,step_six (n+1)]
    nlinarith

theorem oos_bounds (n : ℕ) :
    2*n^3+3*n^2 ≤ 72*countOOS n + 6*n + 16 ∧
      72*countOOS n + 6*n ≤ 2*n^3+3*n^2+9 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 6
    · interval_cases n <;> decide
    · obtain ⟨k,rfl⟩ : ∃ k, n=k+6 := ⟨n-6,by omega⟩
      obtain ⟨l,u⟩ := ih k (by omega)
      constructor
      · nlinarith only [l,oos_six k]
      · nlinarith only [u,oos_six k]

theorem quad_count (r : ℕ) : 6*((r+3).choose 3) = (r+1)*(r+2)*(r+3) := by
  induction r with
  | zero => decide
  | succ r ih =>
    have t (k : ℕ) : 2*((k+2).choose 2) = (k+1)*(k+2) := by
      induction k with
      | zero => decide
      | succ k hk =>
        rw [show k+1+2=(k+2).succ by omega,Nat.choose_succ_succ,Nat.choose_one_right]
        nlinarith
    rw [show r+1+3=(r+3).succ by omega,Nat.choose_succ_succ]
    have ht := t (r+1)
    change 2*((r+3).choose 2) = _ at ht
    nlinarith only [ih,ht]

/-- The two restricted prefix tests and all coefficients past the
chosen final cutoff fit inside the dimension of the period space. -/
theorem cost_bound {l r n : ℕ} (hn : 24 ≤ n) (hl : 3*l ≤ 2*n)
    (hr : 5*(r+2) ≤ 2*n) :
    2*countOOS l + (r+3).choose 3 ≤ countOOS n := by
  have l₂ := Nat.pow_le_pow_left hl 2
  have l₃ := Nat.pow_le_pow_left hl 3
  have r₃ := Nat.pow_le_pow_left hr 3
  have u : 6*((r+3).choose 3) ≤ (r+2)^3 := by
    rw [quad_count]
    nlinarith
  have pos : 18*n+102 ≤ n^2 := by nlinarith
  nlinarith only [(oos_bounds n).1,(oos_bounds l).2,l₂,l₃,r₃,u,pos,
    Nat.zero_le (n^3),Nat.zero_le l]

def prefixSize (n : ℕ) := n - (n/3+1)
def lastSize (n : ℕ) := 2*n/5 - 2

theorem fits {n : ℕ} (hn : 24 ≤ n) :
    2*countOOS (prefixSize n) + (lastSize n+3).choose 3 ≤ countOOS n := by
  apply cost_bound hn
  · unfold prefixSize
    omega
  · unfold lastSize
    omega

#print axioms TasakaFour.Column.oos_bounds
#print axioms TasakaFour.Column.fits
end TasakaFour.Column
