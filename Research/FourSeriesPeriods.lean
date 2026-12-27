import FourSeriesTri

/-!
# A unique sequence of periods for a triangular Jacobi functional

The order of the coefficients is reversed in the last letter. A
vanishing initial row makes every one of the periods restricted.
-/
namespace TasakaFour.Column.Series
noncomputable section
open Finset BrownThree Moments
open TasakaFour.SliceForm (Binary Hom Parity ZeroTrace slide)
variable {s n r k : ℕ} {p : Binary}
open FaceConditions Recovery
variable {F : Triple.Form} {Q V : Family} {m : ℕ}

def periods (Q : Family) : Family
  | 0 => start Q
  | i+1 => periods (tail Q) i

theorem weight_sum (Q : Family) (r : ℕ) (x y : ℚ) :
    Q r x y = ∑ i ∈ range (r+1), mark (r-i) (periods Q i) x y := by
  induction r generalizing Q with
  | zero => rw [sum_range_one,periods,Nat.sub_self,mark_zero,start]; ring
  | succ r ih =>
    rw [sum_range_succ',periods,Nat.sub_zero]
    simp only [periods,Nat.succ_sub_succ_eq_sub]
    have a := ih (tail Q)
    rw [tail] at a
    linear_combination a

theorem weight_unique (Q P : Family) (v : ∀ r ≤ m, ∀ x y,
    Q r x y = ∑ i ∈ range (r+1), mark (r-i) (P i) x y) (r : ℕ) (hr : r ≤ m) :
    P r = periods Q r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    funext x y
    have a := v r hr x y
    have b := weight_sum Q r x y
    have e : (∑ i ∈ range r, mark (r-i) (P i) x y) =
        ∑ i ∈ range r, mark (r-i) (periods Q i) x y := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [ih i this (by omega)]
    rw [sum_range_succ,e,Nat.sub_self,mark_zero] at a
    rw [sum_range_succ,Nat.sub_self,mark_zero] at b
    linear_combination 4*b - 4*a

theorem Chain.extract (c : Chain n m Q V) (r : ℕ) (hr : r ≤ m) :
    Hom (2*(n+r)) (periods Q r) ∧ Parity (periods Q r) ∧ ZeroTrace (periods Q r) ∧
      ∀ x y, V r x y = ∑ i ∈ range (r+1), rise (r-i) (periods Q i) x y := by
  induction r generalizing n m Q V with
  | zero =>
    rw [periods,add_zero]
    refine ⟨c.head_hom,c.head_sign,c.head_trace,fun x y => ?_⟩
    rw [sum_range_one,periods,Nat.sub_self,c.initial]
  | succ r ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
    obtain ⟨a,b,d,e⟩ := ih c.shorten (by omega)
    rw [periods,show n+(r+1)=n+1+r by omega]
    refine ⟨a,b,d,fun x y => ?_⟩
    rw [sum_range_succ',periods,Nat.sub_zero]
    simp only [periods,Nat.succ_sub_succ_eq_sub]
    have l := e x y
    rw [moveTail] at l
    linear_combination l

theorem axis (Q : Family) (z : ∀ r ≤ m, ∀ y, Q r 0 y = 0) (r : ℕ) (h : r ≤ m)
    (y : ℚ) : periods Q r 0 y = 0 := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have a := weight_sum Q r 0 y
    have u : (∑ i ∈ range r, mark (r-i) (periods Q i) 0 y) = 0 := by
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      rw [mark,ih i this (by omega),mul_zero]
    rw [z r h,sum_range_succ,u,Nat.sub_self,mark_zero] at a
    linarith

theorem extract_periods (h : TriJac s F) (r : ℕ) (hr : r ≤ s) :
    let p := periods (diag F s)
    Hom (2*r) (p r) ∧ Parity (p r) ∧ ZeroTrace (p r) ∧
    (∀ x y, diag F s r x y = ∑ i ∈ range (r+1), mark (r-i) (p i) x y) ∧
    (∀ x y, interleave F s r x y = ∑ i ∈ range (r+1), rise (r-i) (p i) x y) := by
  obtain ⟨a,b,d,e⟩ := (diag_chain h).extract r hr
  rw [zero_add] at a
  exact ⟨a,b,d,weight_sum _ _,e⟩

theorem interior_axis (h : TriJac s F) (r : ℕ) (hr : r ≤ s) (y : ℚ) :
    periods (diag (Curvature.interior F) s) r 0 y = 0 := by
  apply axis (m:=s) _ _ r hr
  intro k _ z
  unfold diag
  have t := Curvature.interior_tri h
  apply sum_eq_zero
  intro i hi
  by_cases l : i=k
  · subst i
    rw [reflectPair,Nat.sub_self,halves_eq (f:=level (Curvature.interior F) (s-k)) (fun i j => t.skew i j _),level,
      (Curvature.interior_axes h _ _).1,zero_div,zero_mul]
  have := mem_range.mp hi
  rw [zero_pow (by omega : 2*(k-i)≠0),zero_mul,mul_zero]

#print axioms TasakaFour.Column.Series.weight_unique
#print axioms TasakaFour.Column.Series.extract_periods
#print axioms TasakaFour.Column.Series.interior_axis
end
end TasakaFour.Column.Series
