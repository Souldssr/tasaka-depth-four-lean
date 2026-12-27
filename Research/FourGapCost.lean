import FourBeforePeriod

/-! # Counting the measurements for a gap of four

The test reuses labels. When the fourth index exceeds the third
by at least two, the preceding periodic slice needs no coefficient.
We may use this label for a Jacobi coefficient instead.
-/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset BrownThree
variable {n : ℕ}

abbrev Wide (n : ℕ) :=
  (i : Head n) × (u : Head n) × Fin (n-4-7*i.val-2*u.val)

abbrev Strip (n : ℕ) := (i : Head n) × Fin (n-2-10*i.val)

def wideCost (n : ℕ) :=
  ∑ i ∈ range (n+1), ∑ u ∈ range (n+1), (n-4-7*i-2*u)

def stripCost (n : ℕ) := ∑ i ∈ range (n+1), (n-2-10*i)

theorem wide_card (n : ℕ) : Fintype.card (Wide n) = wideCost n := by
  unfold Wide Head wideCost
  simp only [Fintype.card_sigma,Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ u : Fin (n+1), (n-4-7*i-2*u.val))]
  apply sum_congr rfl
  intro i _
  rw [Fin.sum_univ_eq_sum_range (fun u => n-4-7*i-2*u)]

theorem strip_card (n : ℕ) : Fintype.card (Strip n) = stripCost n := by
  unfold Strip Head stripCost
  simp only [Fintype.card_sigma,Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => n-2-10*i)]

theorem strip_bound (n : ℕ) : 20*stripCost n ≤ (n+3)^2 := by
  suffices ∀ l m : ℕ, 20*(∑ i ∈ range l, (m-2-10*i)) ≤ (m+3)^2 from this _ _
  intro l
  induction l with
  | zero => simp
  | succ l ih =>
    intro m
    rw [sum_range_succ']
    have e : (∑ i ∈ range l, (m-2-10*(i+1))) = ∑ i ∈ range l, (m-10-2-10*i) :=
      sum_congr rfl (fun i _ => by omega)
    rw [e]
    by_cases t : m < 10
    · have v : (∑ i ∈ range l, (m-10-2-10*i)) = 0 :=
        sum_eq_zero fun i _ => by omega
      rw [v]
      interval_cases m <;> decide
    obtain ⟨a,rfl⟩ : ∃ a, m=a+10 := ⟨m-10,by omega⟩
    rw [Nat.add_sub_cancel,show a+10-2-10*0=a+8 by omega]
    nlinarith only [ih a]

theorem stepCost (l m : ℕ) :
    4*(∑ u ∈ range l, (m-4-2*u)) ≤ (m-3)^2 := by
  induction l generalizing m with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ']
    have e : (∑ u ∈ range l, (m-4-2*(u+1))) = ∑ u ∈ range l, (m-2-4-2*u) :=
      sum_congr rfl (fun u _ => by omega)
    rw [e]
    have t := ih (m-2)
    by_cases h : m < 5
    · rw [show m-2-3=0 by omega] at t
      rw [show m-4-2*0=0 by omega,add_zero]
      exact le_trans t (by simp)
    obtain ⟨a,rfl⟩ : ∃ a, m=a+5 := ⟨m-5,by omega⟩
    rw [show a+5-4-2*0=a+1 by omega,show a+5-3=a+2 by omega]
    rw [show a+5-2-3=a by omega] at t
    nlinarith only [t]

theorem squareCost (l m : ℕ) :
    168*(∑ i ∈ range l, (m-7*i-3)^2) ≤ (2*m+1)^3 := by
  induction l generalizing m with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ']
    have e : (∑ i ∈ range l, (m-7*(i+1)-3)^2) = ∑ i ∈ range l, (m-7-7*i-3)^2 :=
      sum_congr rfl (fun i _ => by rw [show m-7*(i+1)=m-7-7*i by omega])
    rw [e]
    by_cases t : m < 7
    · have z : (∑ i ∈ range l, (m-7-7*i-3)^2) = 0 := by
        apply sum_eq_zero
        intro i _
        rw [show m-7-7*i-3=0 by omega]
        decide
      rw [z]
      interval_cases m <;> decide
    obtain ⟨a,rfl⟩ : ∃ a, m=a+7 := ⟨m-7,by omega⟩
    rw [Nat.add_sub_cancel,show a+7-7*0-3=a+4 by omega]
    nlinarith only [ih a]

theorem wide_bound (n : ℕ) : 672*wideCost n ≤ (2*n+1)^3 := by
  have e : 4*wideCost n ≤ ∑ i ∈ range (n+1), (n-7*i-3)^2 := by
    rw [wideCost,mul_sum]
    apply sum_le_sum
    intro i _
    rw [show n-4-7*i=n-7*i-4 by omega]
    exact stepCost _ _
  have h := squareCost (n+1) n
  omega

theorem gap_cost (hn : 48 ≤ n) :
    price (n-3) + price (n-4) + wideCost n + stripCost n ≤ countOOS n := by
  obtain ⟨t,rfl⟩ : ∃ t, n=t+48 := ⟨n-48,by omega⟩
  rw [show t+48-3=t+45 by omega,show t+48-4=t+44 by omega]
  nlinarith only [price_bound (t+45),price_bound (t+44),wide_bound (t+48),strip_bound (t+48),
    (oos_bounds (t+48)).1,Nat.zero_le t,Nat.zero_le (t^2),Nat.zero_le (t^3)]

#print axioms TasakaFour.Column.Recovery.gap_cost

end
end TasakaFour.Column.Recovery
