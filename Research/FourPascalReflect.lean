import FourPascal

/-! # Reflection of a series in even columns of Pascal's triangle -/
namespace TasakaFour.Pascal
noncomputable section
open Finset

private def jump2 : ℕ → ℕ → ℕ → ℚ
  | 0, j, x => x.choose j
  | k+1, j, x => jump2 k j (x+2) - jump2 k j x

private theorem jump2_zero (k x : ℕ) : jump2 (k+1) 0 x = 0 := by
  induction k generalizing x with
  | zero => simp [jump2]
  | succ k ih => rw [jump2,ih,ih,sub_zero]

private theorem jump2_succ (k j x : ℕ) :
    jump2 (k+1) (j+1) x = jump2 k j (x+1) + jump2 k j x := by
  induction k generalizing x with
  | zero =>
    simp only [jump2,Nat.choose_succ_succ,Nat.cast_add]
    ring
  | succ k ih =>
    rw [jump2,ih,ih]
    simp only [jump2,show x+2+1=x+1+2 by omega]
    ring

private theorem jump2_vanish {k j : ℕ} (h : j < k) (x : ℕ) : jump2 k j x = 0 := by
  induction k generalizing j x with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => exact jump2_zero k x
    | succ j => rw [jump2_succ,ih (by omega),ih (by omega),add_zero]

private theorem jump2_pos {k j x : ℕ} (h : k ≤ j) (t : j ≤ x) : 0 < jump2 k j x := by
  induction k generalizing j x with
  | zero => rw [jump2]; exact_mod_cast Nat.choose_pos t
  | succ k ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [jump2_succ]
      exact add_pos (ih (by omega) (by omega)) (ih (by omega) (by omega))

private def jet (m : ℕ) (w : ℕ → ℚ) (k x : ℕ) : ℚ :=
  ∑ i ∈ range (m+1), jump2 k (2*i+2) x * w i

private theorem advance (m k x : ℕ) (w : ℕ → ℚ) :
    jet m w (k+1) x = jet m w k (x+2) - jet m w k x := by
  simp only [jet,jump2,sub_mul,sum_sub_distrib]

private theorem reflect_jet {m x N : ℕ} {w : ℕ → ℚ}
    (h : ∀ a b : ℕ, a+b=N → series 2 m w (x+2*a) = series 2 m w (x+2*b))
    (k a b : ℕ) (l : a+b+k=N) :
    jet m w k (x+2*a) = (-1)^k * jet m w k (x+2*b) := by
  induction k generalizing a b with
  | zero =>
    simpa only [series,jet,jump2,pow_zero,one_mul,add_comm 2] using h a b (by omega)
  | succ k ih =>
    have u := ih (a+1) b (by omega)
    have v := ih a (b+1) (by omega)
    rw [show x+2*(a+1)=x+2*a+2 by omega] at u
    rw [show x+2*(b+1)=x+2*b+2 by omega] at v
    rw [advance,advance,u,v,pow_succ]
    ring

theorem reflect_zero {m x N : ℕ} {w : ℕ → ℚ} (hx : 2*m+2 ≤ x) (hn : 2*m+1 ≤ N)
    (h : ∀ a b : ℕ, a+b=N → series 2 m w (x+2*a) = series 2 m w (x+2*b)) :
    ∀ i ≤ m, w i = 0 := by
  have last {m : ℕ} (hx : 2*m+2 ≤ x) (hn : 2*m+1 ≤ N)
      (h : ∀ a b : ℕ, a+b=N → series 2 m w (x+2*a) = series 2 m w (x+2*b)) : w m = 0 := by
    have top (u : ℕ) : jet m w (2*m+1) u = jump2 (2*m+1) (2*m+2) u * w m := by
      unfold jet
      rw [sum_range_succ,sum_eq_zero,zero_add]
      intro i hi
      have := mem_range.mp hi
      rw [jump2_vanish (by omega),zero_mul]
    have z := reflect_jet h (2*m+1) 0 (N-(2*m+1)) (by omega)
    rw [top,top,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul,neg_one_mul] at z
    have zm : w m = 0 := by
      have e := eq_neg_iff_add_eq_zero.mp z
      rw [← add_mul] at e
      exact (mul_eq_zero.mp e).resolve_left
        (add_pos (jump2_pos (by omega) (by omega)) (jump2_pos (by omega) (by omega))).ne'
    exact zm
  induction m with
  | zero =>
    intro i hi
    rw [show i=0 by omega]
    exact last hx hn h
  | succ m ih =>
    have z := last hx hn h
    have drop (u : ℕ) : series 2 (m+1) w u = series 2 m w u := by
      rw [series,sum_range_succ,z,mul_zero,add_zero]
      rfl
    intro i hi
    rcases eq_or_lt_of_le hi with rfl|hv
    · exact z
    exact ih (by omega) (by omega) (fun a b l => by rw [← drop,← drop,h a b l]) i (by omega)

#print axioms TasakaFour.Pascal.reflect_zero
end
end TasakaFour.Pascal
