import FourGridNear

/-! # A common bound on the third position and the shifted final position -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {A B C D k m r : ℕ}

structure HighThird (q : Rows n) (C : ℕ) : Prop where
  eqn : Vanishes (Z n) q
  sym : PairZero (values q)
  caps : ∀ i j k d, values q i j k d ≠ 0 → i < C ∧ j < C ∧ k ≤ C ∧ d ≤ C+1
  pos : 3 ≤ C
  edge : values q 0 0 (C-2) (C+1) = 0

namespace HighThird
variable (h : HighThird q C)
include h

theorem out (i j k d : ℕ) (b : C ≤ i ∨ C ≤ j ∨ C < k ∨ C+1 < d) :
    values q i j k d = 0 := by
  by_contra ne
  have := h.caps _ _ _ _ ne
  omega

theorem bound : FrontBound C (values q) := by
  intro i j k d ne
  have := h.caps _ _ _ _ ne
  omega

theorem side (i j d : ℕ) : values q i j C d = values q j i C d := by
  by_cases t : i+j+C+d=n
  · refine third_sym (equation_of_column h.eqn) ?_ i j d t
    intro a b c r ne
    have := h.caps _ _ _ _ ne
    omega
  rw [off_weight _ _ _ _ _ t,off_weight _ _ _ _ _ (by omega)]

theorem at_last (i j k : ℕ) : values q i j k C = values q j i k C := by
  have u := (pair_iff _).mp h.sym i j k C
  rw [cross,both,both,h.side i j,h.out k C i j (by omega),h.out C k i j (by omega),
    h.out k C j i (by omega),h.out C k j i (by omega)] at u
  linear_combination u

theorem upper (k i j : ℕ) : values q k i j (C+1) = values q k j i (C+1) := by
  refine jump_detect (fun x y => values q k x y (C+1)) (i+j) ?_ i j rfl
  intro a x _
  rw [neg_jump]
  change -lowerSum (level (mid (values q) (C+1)) k) a x = 0
  rw [h.bound.row h.sym (equation_of_column h.eqn) (unbounded_box q) _ _ _ _ (by omega),
    neg_neg]
  apply sum_eq_zero
  intro r hr
  have := mem_range.mp hr
  rw [h.out _ _ _ _ (by omega),mul_zero]

theorem row (k x a : ℕ) :
    lowerSum (level (mid (values q) C) k) (a+1) x =
    values q k x C (a+1) - bin (a+1) a * values q k x a (C+1) := by
  have u := move_all (equation_of_column h.eqn) (unbounded_box q) (a+1) k x C
  have z : jump (a+1) k (fun i j => values q i j x C) = 0 :=
    jump_vanish fun i j _ => h.at_last i j x
  have v := jump_edge (values q k x) C a
    (fun i j hj => (h.out k x i j (by omega)).trans (h.out k x j i (by omega)).symm)
  rw [h.out k x (C+1) a (by omega)] at v
  rw [z,v,neg_jump (a+1) x] at u
  change lowerSum (fun i j => values q k i j C - values q k j i C) (a+1) x = _
  linear_combination -u

theorem tri : TriJac (n-C) (mid (values q) C) := by
  constructor
  · intro i j k ne
    by_contra bad
    exact ne (by rw [mid,between,off_weight _ _ _ _ _ (by omega),
      off_weight _ _ _ _ _ (by omega),sub_zero])
  · intro i j k
    unfold mid between
    ring
  · intro i j k
    unfold mid between
    linear_combination h.at_last k i j - h.at_last k j i - h.at_last j i k
  intro a x y _
  have eq : lowerSum (level (mid (values q) C) y) a x =
      lowerSum (level (mid (values q) C) x) a y := by
    cases a with
    | zero => simp [lowerSum]
    | succ a =>
      rw [h.row,h.row,h.side y x,h.bound.symm h.sym (C+1) y x a (by omega)]
  simpa only [lowerSum,level,mul_sub,sum_sub_distrib] using sub_eq_zero.mpr eq

end HighThird

#print axioms TasakaFour.Column.Curvature.HighThird.tri
#print axioms TasakaFour.Column.Curvature.HighThird.upper
end
end TasakaFour.Column.Curvature
