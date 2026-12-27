import FourTransport

/-! # A commutator identity valid all the way down to the larger initial maximum -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {A B C D m d r k : ℕ}

def StartsBelow (q : Rows n) (m : ℕ) : Prop :=
  ∀ i j k d, values q i j k d ≠ 0 → i ≤ m ∧ j ≤ m

namespace StartsBelow
variable (b : StartsBelow q m) (e : Vanishes (Z n) q) (s : PairZero (values q))

include b s in
theorem cancel (x y a : ℕ) :
    jump a m (values q x y) = jump a m (values q y x) := by
  unfold jump
  apply sum_congr rfl
  intro i hi
  congr 1
  let j := a+m-i
  have gt : m < j := by have := mem_range.mp hi; unfold j; omega
  change values q x y j i - values q x y i j = values q y x j i - values q y x i j
  have v := both_swap s x y i j
  have z (i j x y : ℕ) (h : m < i ∨ m < j) : values q i j x y = 0 := by
    by_contra ne
    have := b i j x y ne
    omega
  rw [both,both,z i j x y (by omega),z j i x y (by omega),
    z i j y x (by omega),z j i y x (by omega)] at v
  linarith

include b e s
theorem side (a x y : ℕ) :
    sideDiff q m x y a =
      lowerSum (level (commFace q m) y) a x - lowerSum (level (commFace q m) x) a y := by
  have v := move_all (equation_of_column e) (unbounded_box q) a x y m
  have w := move_all (equation_of_column e) (unbounded_box q) a y x m
  rw [b.cancel s x y a] at v
  have t : sideDiff q m x y a =
      -(jump a x (fun i j => values q i j y m) + jump a y (fun i j => values q x i j m)) +
        (jump a y (fun i j => values q i j x m) + jump a x (fun i j => values q y i j m)) := by
    unfold sideDiff third
    linear_combination v - w
  rw [t]
  simp only [jump,lowerSum,← sum_add_distrib,← sum_neg_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold level commFace frontComm
  ring

theorem tri : TriJac (n-m) (commFace q m) ↔ ThirdEven q m := by
  constructor
  · intro p x y a
    exact sub_eq_zero.mp ((b.side e s a x y).trans (sub_eq_zero.mpr (p.move a x y)))
  intro p
  refine ⟨fun i j k v => by have := comm_wt _ _ _ _ _ v; omega,comm_skew _ _,comm_jac _ _,?_⟩
  intro a x y _
  have t := b.side e s a x y
  rw [sideDiff,p,sub_self] at t
  simpa only [lowerSum,level,mul_sub,sum_sub_distrib] using t.symm

end StartsBelow

theorem HighThird.corrected_tri (h : HighThird q (m+1)) (u : HighThird.Link q (m+1)) :
    (∀ x a d, two (corrected q m x) a d = 0) ↔ TriJac (n-m) (commFace q m) := by
  have v : StartsBelow q m := by
    intro x y k d ne
    have := h.caps _ _ _ _ ne
    omega
  rw [h.corrected_binary u,v.tri h.eqn h.sym]

#print axioms TasakaFour.Column.Curvature.StartsBelow.side
#print axioms TasakaFour.Column.Curvature.StartsBelow.tri
#print axioms TasakaFour.Column.Curvature.HighThird.corrected_tri
end
end TasakaFour.Column.Curvature
