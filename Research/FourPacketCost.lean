import FourPeriodPacket

/-! # The dimension of the simultaneous period readings

Group the labels by floor(7r/4) + d - 1. Counting two successive
groups together keeps the rounding estimate valid from n = 48.
-/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
open BrownThree Module

def rowSize (s : ℕ) := ∑ i ∈ Finset.range s, (1+periodDim (i-1))
def packetCost (n : ℕ) := ∑ a ∈ Finset.range n, rowSize ((4*a+3)/7)

abbrev Packets (n : ℕ) := (a : Fin n) → (i : Fin ((4*a.val+3)/7)) → Packet (i.val+1)

theorem packets_dim (n : ℕ) : finrank ℚ (Packets n) = packetCost n := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_pi_fintype,packet_dim,show ∀ i : ℕ, i+1-2=i-1 by intro i; omega]
  simp only [Fin.sum_univ_eq_sum_range (fun i => 1+periodDim (i-1))]
  exact Fin.sum_univ_eq_sum_range (fun a => rowSize ((4*a+3)/7)) n

theorem os_up (n : ℕ) : countOS n ≤ countOS (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases t : n<6
    · interval_cases n <;> decide
    obtain ⟨k,rfl⟩ : ∃ k, n=k+6 := ⟨n-6,by omega⟩
    rw [show k+6+1=k+1+6 by omega,step_six,step_six]
    have := ih k (by omega)
    omega

theorem row_formula (s : ℕ) : rowSize s = s + countOS (s-2) := by
  induction s with
  | zero => rw [rowSize,sum_range_zero]; decide
  | succ s ih =>
    rw [rowSize,sum_range_succ,← rowSize,ih,periodDim_eq]
    rcases s with _|_|s
    · decide
    · decide
    rw [show s+2-1=s+1 by omega,periodsAt,show s+2-2=s by omega,show s+2+1-2=s+1 by omega]
    have := os_up s
    omega

theorem row_upper (s : ℕ) : 12*rowSize s ≤ s^2+8*s+7 := by
  rw [row_formula]
  rcases s with _|_|s
  · decide
  · decide
  rw [show s+1+1-2=s by omega]
  nlinarith only [os_upper s]

theorem packet_group (a : ℕ) :
    588 * rowSize ((4*a+3)/7) + (4*a+3-7*((4*a+3)/7))*(8*a+56) ≤
      16*a^2+248*a+520 := by
  let m := (4*a+3)/7
  let b := 4*a+3-7*m
  have t : b+7*m=4*a+3 := by dsimp [b,m]; omega
  have u : b ≤ 6 := by dsimp [b,m]; omega
  have h : b*(8*a+56) ≤ b*(b+14*m+56) := Nat.mul_le_mul_left _ (by omega)
  change 588*rowSize m + b*(8*a+56) ≤ _
  nlinarith only [h,row_upper m,congrArg (fun t : ℕ => t*t+56*t) t]

theorem packet_two (a : ℕ) :
    588 * (rowSize ((4*a+3)/7) + rowSize ((4*(a+1)+3)/7)) ≤
      32*a^2 + 504*a + 1136 := by
  let b := 4*a+3-7*((4*a+3)/7)
  let c := 4*(a+1)+3-7*((4*(a+1)+3)/7)
  have t : 3 ≤ b+c := by
    dsimp [b,c]
    by_cases f : (4*(a+1)+3)/7=(4*a+3)/7 <;> omega
  have h := Nat.mul_le_mul_right (8*a+56) t
  dsimp [b,c] at h
  nlinarith only [packet_group a,packet_group (a+1),h,Nat.zero_le (4*(a+1)+3-7*((4*(a+1)+3)/7))]

theorem packet_upper (n : ℕ) :
    1764 * packetCost n ≤ 16*n^3 + 330*n^2 + 980*n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|_|n
    · simp [packetCost]
    · simp [packetCost,rowSize]
    rw [packetCost,sum_range_succ,sum_range_succ,← packetCost]
    nlinarith only [ih n (by omega),packet_two n]

theorem packet_fits (hn : 48 ≤ n) :
    price (n-2) + price (n-3) + packetCost n ≤ countOOS n := by
  obtain ⟨t,rfl⟩ : ∃ t, n=t+48 := ⟨n-48,by omega⟩
  rw [show t+48-2=t+46 by omega,show t+48-3=t+45 by omega]
  nlinarith only [price_bound (t+46),price_bound (t+45),packet_upper (t+48),
    (oos_bounds (t+48)).1,Nat.zero_le t,Nat.zero_le (t^2),Nat.zero_le (t^3)]

#print axioms TasakaFour.Column.Recovery.packet_fits


end
end TasakaFour.Column.Recovery
