import FourLast

/-! # Symmetry forced by a strict maximum in the third slot -/
namespace TasakaFour.Column
noncomputable section
open Finset
variable {n : ℕ}

/-- The strictly triangular part of the pair equation detects its
whole skew part. The term with i=a-1 is its last nonzero coefficient. -/
theorem jump_detect (g : Slice) (S : ℕ)
    (h : ∀ a b, a+b=S → jump a b g = 0) :
    ∀ i j, i+j=S → g i j = g j i := by
  have aux (i : ℕ) : ∀ j, i < j → i+j=S → g i j = g j i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro j hij he
      have e := h (i+1) (j-1) (by omega)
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

theorem third_sym {q : Tensor} {C : ℕ} (he : Equation n q)
    (hc : ∀ a b c d, q a b c d ≠ 0 → b < C ∧ c ≤ C)
    (a b d : ℕ) (ht : a+b+C+d=n) :
    q a b C d = q b a C d := by
  have z (x y) : q x C y d = 0 := by
    by_contra ne
    exact (lt_irrefl C) (hc _ _ _ _ ne).1
  refine jump_detect (fun i j => q i j C d) (a+b) ?_ a b rfl
  intro x y hxy
  have eq := he x y C d (by omega)
  have j : jump x C (fun i j => q y i j d) = 0 := by
    apply jump_vanish
    intro i k hi
    have l : q y i k d = 0 := by
      by_contra ne
      exact (hc _ _ _ _ ne).1.not_ge hi.le
    have r : q y k i d = 0 := by
      by_contra ne
      exact hi.not_ge (hc _ _ _ _ ne).2
    exact l.trans r.symm
  have r : pair x (x+d) (fun i j => q y C i j) = 0 := by
    apply pair_sym
    intro i k _
    have u (s t) : q y C s t = 0 := by
      by_contra ne
      exact (lt_irrefl C) (hc _ _ _ _ ne).1
    rw [u,u]
  have f := jump_flip x y (fun i j => q i j C d)
  have g := jump_flip x C (fun i j => q y i j d)
  linear_combination eq - f - g - j - r - z y x

#print axioms TasakaFour.Column.jump_detect
#print axioms TasakaFour.Column.third_sym
end
end TasakaFour.Column
