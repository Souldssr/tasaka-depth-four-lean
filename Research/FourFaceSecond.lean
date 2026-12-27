import FourThird

/-!
# Recover the second face from swaps of weight at least half the total

The last two entries of the second face are first forced to commute.
For a fixed d < m the remaining skew part can be read off from just
the initial rows of the strictly triangular operator.
-/
namespace TasakaFour.Column
noncomputable section
open Finset

/-- The strictly triangular part of the pair equation detects its
whole skew part from the rows up to the middle. The term with i=a-1 is its last nonzero coefficient. -/
theorem jump_half (g : Slice) (S : ℕ)
    (h : ∀ a b, a+b=S → a ≤ b+1 → jump a b g = 0) :
    ∀ i j, i+j=S → g i j = g j i := by
  have aux (i : ℕ) : ∀ j, i < j → i+j=S → g i j = g j i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro j hij he
      have e := h (i+1) (j-1) (by omega) (by omega)
      unfold jump at e
      rw [sum_range_succ] at e
      have z : (∑ x ∈ range i, bin (i+1) x *
          (g (i+1+(j-1)-x) x - g x (i+1+(j-1)-x))) = 0 := by
        apply sum_eq_zero
        intro x hx
        have := mem_range.mp hx
        rw [ih x this (i+1+(j-1)-x) (by omega) (by omega),sub_self,mul_zero]
      rw [z,zero_add,show i+1+(j-1)-i=j by omega] at e
      have pos : 0 < bin (i+1) i := by
        unfold bin
        exact_mod_cast Nat.choose_pos (by omega)
      exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left pos.ne')).symm
  intro i j e
  rcases lt_trichotomy i j with h|rfl|h
  · exact aux i j h e
  · rfl
  · exact (aux j i h (by omega)).symm


variable {n m : ℕ} {q : Tensor}

theorem second_recover (he : Equation n q) (hb : Box n m q) (hn : n < 3*m)
    (h₁ : ∀ b c d, n ≤ 2*(b+m) → q b m c d = 0)
    (h₂ : ∀ b c d, n ≤ 2*(c+d) → q b m c d = q b m d c) :
    ∀ b c d, q b m c d = 0 := by
  have tail : Tail m q := fun a b c d h => (hb a b c d h).2.2
  have eq (b c d : ℕ) : q b m c d = q b m d c := by
    by_cases h : n ≤ 2*(c+d)
    · exact h₂ b c d h
    by_cases u : n ≤ 2*(b+m)
    · rw [h₁ b c d u,h₁ b d c u]
    have off (x y : ℕ) (ht : b+m+x+y ≠ n) : q b m x y = 0 := by
      by_contra ne
      exact ht (hb b m x y ne).1
    rw [off c d (by omega),off d c (by omega)]
  have main (a b d : ℕ) (ht : a+b+m+d=n) :
      q b m a d = -jump a b (fun i j => q i j m d) := by
    have t := second_face he tail a b d ht
    rw [pair_sym (g := fun i j => q b m i j) (fun i j _ => eq b i j),add_zero] at t
    exact t
  have small (b a d : ℕ) (hd : d < m) : q b m a d = 0 := by
    by_cases ht : a+b+m+d=n
    · let g : Slice := fun i j => q i j m d
      have hs : ∀ i j, i+j=a+b → g i j = g j i := by
        refine jump_half g (a+b) ?_
        intro x y hxy hl
        have t := main x y d (by omega)
        rw [h₁ y x d (by omega)] at t
        exact neg_eq_zero.mp t.symm
      rw [main a b d ht]
      have hz : jump a b g = 0 := by
        unfold jump
        apply sum_eq_zero
        intro i hi
        have := mem_range.mp hi
        rw [hs (a+b-i) i (by omega),sub_self,mul_zero]
      exact (congrArg Neg.neg hz).trans neg_zero
    · by_contra ne
      exact ht (by have := (hb b m a d ne).1; omega)
  intro b c d
  by_cases hd : d < m
  · exact small b c d hd
  by_cases hc : c < m
  · exact (eq b c d).trans (small b d c hc)
  by_contra ne
  have := hb b m c d ne
  omega

#print axioms TasakaFour.Column.jump_half
#print axioms TasakaFour.Column.second_recover
end
end TasakaFour.Column
