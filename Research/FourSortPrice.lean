import FourFrontPrice

/-! # Sorted entries and the remaining period packets -/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
variable {A B C D : ℕ}
open BrownThree


def sortLine (n s : ℕ) := sortCost s (rimL n s)
def sortTotal (n : ℕ) := ∑ s ∈ Finset.range (rimSpan n), sortLine n s

theorem sort_low (n s : ℕ) : 12*sortLine n s ≤ (s+3)^2+3 :=
  (Nat.mul_le_mul_left 12 (min_le_left _ _)).trans (os_upper (s+3))

theorem sort_high (n g i : ℕ) (h : g+i<rimSpan n) :
    12*sortLine n (g+i) ≤ 3*(2*n-3*g-2-3*i)^2 := by
  have s : g+i+2-2*rimL n (g+i) ≤ 2*n-3*g-2-3*i := by
    unfold rimL cutIndex
    unfold rimSpan at h
    omega
  have z := (Nat.mul_le_mul_left 4
    (min_le_right (countOS (g+i+3)) (quarterSq (g+i+2-2*rimL n (g+i))))).trans
    (quarter_le _)
  unfold sortLine sortCost
  nlinarith only [z,Nat.pow_le_pow_left s 2]

theorem sort_bound (n : ℕ) :
    26244*sortTotal n ≤ 152*n^3+2295*n^2+15147*n+24786 := by
  let g := 5*n/9
  let t := rimSpan n - g
  have e : g+t = rimSpan n := by unfold t g rimSpan; omega
  have a : 12*(∑ i ∈ Finset.range g, sortLine n i) ≤
      ∑ i ∈ Finset.range g, ((i+3)^2+3) := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun i _ => sort_low n i
  have b : 12*(∑ i ∈ Finset.range t, sortLine n (g+i)) ≤
      3*descendingSquares 3 (2*n-3*g-2) t := by
    rw [descendingSquares,Finset.mul_sum,Finset.mul_sum]
    exact sum_le_sum fun i hi => sort_high _ _ _ (by have := mem_range.mp hi; omega)
  have hg : 9*g ≤ 5*n := by unfold g; omega
  have ht : 3*(2*n-3*g-2) ≤ n+3 := by unfold g; omega
  rw [sortTotal,← e,sum_range_add]
  nlinarith only [a,b,squares_offset g,squares_three (2*n-3*g-2) t,
    hg,ht,Nat.pow_le_pow_left hg 2,Nat.pow_le_pow_left hg 3,
    Nat.pow_le_pow_left ht 2,Nat.pow_le_pow_left ht 3]

theorem rim_price (n : ℕ) :
    rimCost n ≤ frontTotal n + sortTotal n + packetCost (rimSpan n) := by
  unfold rimCost frontTotal sortTotal packetCost
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold rimLine faceCost frontLine sortLine segCost
  omega

theorem rim_fits_large (hn : 90 ≤ n) : rimCost n ≤ countOOS n := by
  have h := front_bound (n:=n) (by omega)
  have k : 3*rimSpan n ≤ 2*n+2 := by unfold rimSpan; omega
  have p : 47628*packetCost (rimSpan n) ≤ 128*n^3+4344*n^2+25944*n+21728 := by
    nlinarith only [k,Nat.pow_le_pow_left k 2,Nat.pow_le_pow_left k 3,packet_upper (rimSpan n)]
  obtain ⟨x,rfl⟩ : ∃ x, n=x+90 := ⟨n-90,by omega⟩
  nlinarith only [h,p,sort_bound (x+90),rim_price (x+90),(oos_bounds (x+90)).1,
    Nat.zero_le x,Nat.zero_le (x^2),Nat.zero_le (x^3)]

#print axioms TasakaFour.Column.Recovery.rim_fits_large


end
end TasakaFour.Column.Recovery
