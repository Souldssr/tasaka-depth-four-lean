import FourThirdTests

/-! # The increasing and decreasing parts of the packet count -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {A B C D k m r : ℕ}

theorem initial_price (a n m : ℕ) :
    72*a^2*(∑ k ∈ Finset.range m, rowSize (depth a n k)) ≤
      32*m^3+120*a*m^2+96*a^2*m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have h : a * depth a n m ≤ 4*m+a :=
      (Nat.mul_le_mul_left _ (min_le_left _ _)).trans (Nat.mul_div_le _ _)
    have b := Nat.mul_le_mul_left (a^2) (row_upper (depth a n m))
    have e : 12*a^2*rowSize (depth a n m) ≤ 16*m^2+40*a*m+16*a^2 := by
      nlinarith only [b,Nat.pow_le_pow_left h 2,Nat.mul_le_mul_left a h]
    nlinarith only [ih,e,Nat.zero_le m,Nat.zero_le a,Nat.zero_le (a*m)]

private def tail (x : ℕ) := x^3+6*x^2+8*x

private theorem step (x b : ℕ) (h : b ≤ x-3) :
    72*rowSize b + tail (x-2) ≤ tail x := by
  by_cases t : x≤2
  · rw [show b=0 by omega,show x-2=0 by omega]
    simp [rowSize,tail]
  obtain ⟨k,rfl⟩ : ∃ k, x=k+3 := ⟨x-3,by omega⟩
  have bk : b≤k := by omega
  rw [show k+3-2=k+1 by omega]
  unfold tail
  nlinarith only [bk,Nat.pow_le_pow_left bk 2,row_upper b]

private theorem end_price (a n k r : ℕ) :
    72*(∑ i ∈ Finset.range r, rowSize (depth a n (k+i))) ≤ tail (n-2*k) := by
  induction r generalizing k with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ',Nat.add_zero]
    have e : (∑ i ∈ Finset.range r, rowSize (depth a n (k+(i+1)))) =
        ∑ i ∈ Finset.range r, rowSize (depth a n (k+1+i)) := by
      apply sum_congr rfl
      intro i _
      rw [show k+(i+1)=k+1+i by omega]
    rw [e]
    have t := step (n-2*k) (depth a n k) (min_le_right _ _)
    rw [show n-2*k-2=n-2*(k+1) by omega] at t
    linarith only [t,ih (k+1)]

theorem both_prices (a n k : ℕ) (h : k ≤ n) :
    72*a^2*priceAt a n ≤ 32*k^3+120*a*k^2+96*a^2*k+
      a^2*((n-2*k)^3+6*(n-2*k)^2+8*(n-2*k)) := by
  have z := Finset.sum_range_add (fun i => rowSize (depth a n i)) k (n-k)
  rw [Nat.add_sub_of_le h] at z
  rw [priceAt,z]
  have e := Nat.mul_le_mul_left (a^2) (end_price a n k (n-k))
  unfold tail at e
  linarith only [initial_price a n k,e]

theorem third_price (n : ℕ) :
    4500*priceAt 3 n ≤ 10*n^3+339*n^2+3512*n+7587 := by
  let k := (3*n+9)/10
  have a : 10*k≤3*n+9 := by dsimp [k]; omega
  have b : 10*(n-2*k)≤4*n := by dsimp [k]; omega
  nlinarith only [both_prices 3 n k (by dsimp [k]; omega),a,b,
    Nat.pow_le_pow_left a 2,Nat.pow_le_pow_left b 2,
    Nat.pow_le_pow_left a 3,Nat.pow_le_pow_left b 3]

theorem upper_price (n : ℕ) :
    143748*priceAt 9 n ≤ 66*n^3+5229*n^2+102984*n+207893 := by
  let k := (9*n+21)/22
  have a : 22*k≤9*n+21 := by dsimp [k]; omega
  have b : 22*(n-2*k)≤4*n := by dsimp [k]; omega
  nlinarith only [both_prices 9 n k (by dsimp [k]; omega),a,b,
    Nat.pow_le_pow_left a 2,Nat.pow_le_pow_left b 2,
    Nat.pow_le_pow_left a 3,Nat.pow_le_pow_left b 3]

#print axioms TasakaFour.Column.Curvature.third_price
#print axioms TasakaFour.Column.Curvature.upper_price
end
end TasakaFour.Column.Curvature
