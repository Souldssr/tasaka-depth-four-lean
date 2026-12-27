import FourSortedLast

/-!
# Counting a collection of tests supported at strict maxima

Use weakly increasing quadruples of total n-1 for the labels. Adding
one to the last entry gives a test on a sorted final face. Adding one
to the second entry gives either of the two coupled readings.
-/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset BrownThree
variable {n : ℕ}

abbrev Label (n : ℕ) := (a : Head n) × Gaps (n+2-4*a.val)

def price (n : ℕ) := ∑ a ∈ range (n+1), countOS (n+2-4*a)

theorem card_label (n : ℕ) : Fintype.card (Label n) = price n := by
  unfold Label Head price
  rw [Fintype.card_sigma]
  simp only [card_gaps]
  rw [Fin.sum_univ_eq_sum_range (fun i => countOS (n+2-4*i))]

theorem os_upper (n : ℕ) : 12*countOS n ≤ n^2+3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases lt : n < 6
    · interval_cases n <;> decide
    obtain ⟨t,rfl⟩ : ∃ t, n=t+6 := ⟨n-6,by omega⟩
    rw [step_six]
    nlinarith only [ih t (by omega)]

theorem price_four (n : ℕ) : price (n+4) = countOS (n+6) + price n := by
  rw [price,price,sum_range_succ',show n+4+2=n+6 by omega,
    show n+4=n+1+3 by omega,sum_range_add]
  have z : (∑ i ∈ range 3, countOS (n+6-4*(n+1+i+1))) = 0 := by
    apply sum_eq_zero
    intro i _
    rw [show n+6-4*(n+1+i+1)=0 by omega]
    decide
  rw [z,add_zero,add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show n+6-4*(i+1)=n+2-4*i by omega]

theorem price_bound (n : ℕ) : 144*price n ≤ (n+4)^3+6*n+50 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases lt : n < 4
    · interval_cases n <;> decide
    obtain ⟨t,rfl⟩ : ∃ t, n=t+4 := ⟨n-4,by omega⟩
    rw [price_four]
    nlinarith only [ih t (by omega),os_upper (t+6)]

theorem three_prices (hn : 48 ≤ n) : 3 * price n ≤ countOOS n := by
  obtain ⟨t,rfl⟩ : ∃ t, n=t+48 := ⟨n-48,by omega⟩
  nlinarith only [price_bound (t+48),(oos_bounds (t+48)).1,
    Nat.zero_le t,Nat.zero_le (t^2),Nat.zero_le (t^3)]

/-- The data attached to an index can be decoded by subtraction in
the natural numbers. No choice of representatives is required. -/
def unpack (u : Label n) : ℕ × ℕ × ℕ × ℕ :=
  let i := u.1.val
  let j := i + u.2.2.val
  let k := j + u.2.1.val
  (i,j,k,n-(i+j+k))

theorem sorted_index {i j k d : ℕ} (wt : i+j+k+d=n)
    (ij : i ≤ j) (jk : j ≤ k) (kd : k < d) :
    ∃ u : Label n, unpack u = (i,j,k,d) := by
  refine ⟨⟨⟨i,by omega⟩,⟨k-j,by dsimp; omega⟩,⟨j-i,by dsimp; omega⟩⟩,?_⟩
  dsimp [unpack]
  rw [Nat.add_sub_of_le ij,Nat.add_sub_of_le jk,show n-(i+j+k)=d by omega]

theorem edge_index {i j k d : ℕ} (wt : i+j+k+d=n)
    (ij : i < j) (jk : j ≤ k+1) (kd : k ≤ d) :
    ∃ u : Label n, unpack u = (i,j-1,k,d+1) :=
  sorted_index (by omega) (by omega) (by omega) (by omega)

#print axioms TasakaFour.Column.Recovery.three_prices
#print axioms TasakaFour.Column.Recovery.sorted_index
#print axioms TasakaFour.Column.Recovery.edge_index
end
end TasakaFour.Column.Recovery
