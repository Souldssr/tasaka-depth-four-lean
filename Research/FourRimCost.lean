import FourSortPrice
import FourCornerRead

/-! # The dimension estimate down to the first weight above the certificates -/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
variable {A B C D : ℕ}
open BrownThree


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

private def line (n s : ℕ) :=
  let d := n-s
  let l := n+2-2*d
  let x := (4*s+3)/7
  frontCost s d l + (min (os (s+3)) (quarterSq (s+2-2*l)) +
    (row x - row (min (s-d) x)))

private def cost (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => cost n r + line n r

private theorem cost_eq (n r : ℕ) :
    (∑ s ∈ Finset.range r, rimLine n s) = cost n r := by
  induction r with
  | zero => simp [cost]
  | succ r ih =>
    rw [sum_range_succ,ih,cost,rimLine,faceCost,sortCost,segCost,
      row_formula,row_formula,os_eq,os_eq,os_eq]
    rfl

theorem corner_fits_large (hn : 96 ≤ n) : rimCost n + cornerCost n ≤ countOOS n := by
  have h := front_bound (n:=n) (by omega)
  have k : 3*rimSpan n ≤ 2*n+2 := by unfold rimSpan; omega
  have p : 47628*packetCost (rimSpan n) ≤ 128*n^3+4344*n^2+25944*n+21728 := by
    nlinarith only [k,Nat.pow_le_pow_left k 2,Nat.pow_le_pow_left k 3,packet_upper (rimSpan n)]
  obtain ⟨x,rfl⟩ : ∃ x, n=x+96 := ⟨n-96,by omega⟩
  nlinarith only [h,p,corner_bound (x+96),sort_bound (x+96),rim_price (x+96),(oos_bounds (x+96)).1,
    Nat.zero_le x,Nat.zero_le (x^2),Nat.zero_le (x^3)]

set_option maxHeartbeats 3800000 in
private theorem small (hn : 48 ≤ n) (lt : n < 96) :
    72*(cost n (rimSpan n) + cornerCost n) + 6*n+16 ≤ 2*n^3+3*n^2 := by
  interval_cases n <;> decide +kernel

theorem corner_fits (hn : 48 ≤ n) : rimCost n + cornerCost n ≤ countOOS n := by
  rcases lt_or_ge n 96 with h|h
  · rw [rimCost,cost_eq]
    have := small hn h
    have := (oos_bounds n).1
    omega
  exact corner_fits_large h

theorem rim_fits (hn : 48 ≤ n) : rimCost n ≤ countOOS n := by
  have := corner_fits hn
  omega

theorem rim_report_le (hn : 48 ≤ n) :
    Module.finrank ℚ (RimReport n) ≤ countOOS n := by
  rw [rim_dim]
  exact rim_fits hn

#print axioms TasakaFour.Column.Recovery.corner_fits
#print axioms TasakaFour.Column.Recovery.rim_fits
#print axioms TasakaFour.Column.Recovery.rim_report_le


end
end TasakaFour.Column.Recovery
