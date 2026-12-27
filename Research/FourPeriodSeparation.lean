import FourSplitCore

/-! # A scaled period and an ordinary period cannot agree -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {g : Slice} {m : ℕ}

theorem separate_periods (sk : ∀ i j, g i j = -g j i)
    (z : ∀ i j, wedge g i j = 0)
    (p : ∀ i j, bin (i+1) i * lowerSum g (j+1) i =
       bin (j+1) j * lowerSum g (i+1) j) (i j : ℕ) : g i j = 0 := by
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    cases j with
    | zero =>
      cases i with
      | zero => exact neg_eq_self.mp (sk _ _).symm
      | succ i => rw [sk,ih _ (by omega),neg_zero]
    | succ j =>
      have w (a : ℕ) : lowerSum g i a = 0 := by
        apply sum_eq_zero
        intro k hk
        rw [ih k (mem_range.mp hk),mul_zero]
      have u := z i (j+1)
      rw [wedge,w] at u
      have v : lowerSum g (i+1) j = bin (i+1) i * g i (j+1) := by
        rw [lowerSum,sum_range_succ,show i+1+j-i=j+1 by omega]
        rw [sum_eq_zero,zero_add]
        intro k hk
        rw [ih k (mem_range.mp hk),mul_zero]
      have e := p i j
      rw [v,mul_left_comm (bin (j+1) j)] at e
      have a := mul_left_cancel₀ (adjacent_ne i) e
      apply (mul_eq_zero.mp (show (bin (j+1) j-1)*g i (j+1)=0 by
        linear_combination u - a)).resolve_left
      exact sub_ne_zero.mpr (bin_next_gt j).ne'

theorem tri_period_zero (p : TriJac s P)
    (u : ∀ i j k, wedge (level P k) i j = 0) (x y z : ℕ) : P x y z = 0 := by
  have vanish (m : ℕ) (h : capped m P) : P x y z = 0 := by
    induction m with
    | zero =>
      rcases x.eq_zero_or_pos with rfl|a
      · rcases y.eq_zero_or_pos with rfl|a
        · exact neg_eq_self.mp (p.skew _ _ _).symm
        exact h _ _ _ (Or.inr a)
      exact h _ _ _ (Or.inl a)
    | succ m ih =>
      have w (i j : ℕ) : P i (m+1) j = 0 := by
        have v := p.below h i j
        have a : ∀ x y, level P m x y = 0 :=
          separate_periods (fun x y => p.skew x y m) (fun x y => u x y m) (p.scale h)
        simp only [lowerSum,a,mul_zero,sum_const_zero] at v
        exact (mul_eq_zero.mp v.symm).resolve_left (adjacent_ne i)
      apply ih
      intro i j k r
      by_cases a : i=m+1
      · rw [a,p.skew,w,neg_zero]
      by_cases b : j=m+1
      · rw [b,w]
      exact h _ _ _ (by omega)
  apply vanish s
  intro i j k r
  by_contra t
  have := p.wt _ _ _ t
  omega

#print axioms TasakaFour.Column.Curvature.separate_periods
#print axioms TasakaFour.Column.Curvature.tri_period_zero
end
end TasakaFour.Column.Curvature
