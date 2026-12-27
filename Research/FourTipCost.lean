import FourTriQuarter

/-! # Counting the smaller commutator test and the two prefix tests -/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset BrownThree
variable {n : ℕ}

abbrev Tip (n : ℕ) := (a : Head n) × Gaps (n+2-10*a.val)

def tipCost (n : ℕ) := ∑ a ∈ range (n+1), countOS (n+2-10*a)

theorem card_tip (n : ℕ) : Fintype.card (Tip n) = tipCost n := by
  unfold Tip Head tipCost
  rw [Fintype.card_sigma]
  simp only [card_gaps]
  rw [Fin.sum_univ_eq_sum_range (fun i => countOS (n+2-10*i))]

theorem tip_ten (n : ℕ) : tipCost (n+10) = countOS (n+12) + tipCost n := by
  rw [tipCost,tipCost,sum_range_succ',show n+10+2=n+12 by omega,
    show n+10=n+1+9 by omega,sum_range_add]
  have z : (∑ i ∈ range 9, countOS (n+12-10*(n+1+i+1))) = 0 := by
    apply sum_eq_zero
    intro i _
    rw [show n+12-10*(n+1+i+1)=0 by omega]
    decide
  rw [z,add_zero,add_comm]
  apply congrArg (fun u => countOS (n+12) + u)
  apply sum_congr rfl
  intro i _
  rw [show n+12-10*(i+1)=n+2-10*i by omega]

theorem tip_bound (n : ℕ) : 360*tipCost n ≤ (n+7)^3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases lt : n < 10
    · interval_cases n <;> decide
    obtain ⟨t,rfl⟩ : ∃ t, n=t+10 := ⟨n-10,by omega⟩
    rw [tip_ten]
    nlinarith only [ih t (by omega),os_upper (t+12)]

def span (n : ℕ) := (7*n-60)/12

theorem span_le (n : ℕ) : span n ≤ n := by unfold span; omega

theorem small_price (hn : 48 ≤ n) :
    2*price n + tipCost n + 2*countOOS (span n) ≤ countOOS n := by
  obtain ⟨t,rfl⟩ : ∃ t, n=t+48 := ⟨n-48,by omega⟩
  have a : 12*span (t+48) ≤ 7*t+276 := by unfold span; omega
  have b := Nat.pow_le_pow_left a 2
  have c := Nat.pow_le_pow_left a 3
  nlinarith only [price_bound (t+48),tip_bound (t+48),(oos_bounds (t+48)).1,
    (oos_bounds (span (t+48))).2,b,c,Nat.zero_le (span (t+48)),
    Nat.zero_le t,Nat.zero_le (t^2),Nat.zero_le (t^3)]

def decodeTip (u : Tip n) : ℕ × ℕ × ℕ × ℕ :=
  let i := u.1.val
  let b := 3*i + u.2.2.val
  let k := b + u.2.1.val
  (i,b+1,k,n-(i+(b+1)+k))

theorem tip_index {i j k d : ℕ} (wt : i+j+k+d=n)
    (ij : 3*i < j) (jk : j ≤ k+1) (kd : k ≤ d) :
    ∃ u : Tip n, decodeTip u = (i,j,k,d) := by
  refine ⟨⟨⟨i,by omega⟩,⟨k+1-j,by dsimp; omega⟩,⟨j-1-3*i,by dsimp; omega⟩⟩,?_⟩
  dsimp [decodeTip]
  rw [show 3*i+(j-1-3*i)=j-1 by omega,show j-1+1=j by omega,
    show j-1+(k+1-j)=k by omega,show n-(i+j+k)=d by omega]

#print axioms TasakaFour.Column.Recovery.small_price
#print axioms TasakaFour.Column.Recovery.tip_index

end
end TasakaFour.Column.Recovery
