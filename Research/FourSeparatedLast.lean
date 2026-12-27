import FourAxisBound

/-! # A separated final maximum under the double bracket equation -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {u v : Triple.Form} {r m : ℕ}
variable {A B C D : ℕ}

def FrontBound (m : ℕ) (f : Tensor) : Prop :=
  ∀ i j k d, f i j k d ≠ 0 → i ≤ m ∧ j ≤ m ∧ k ≤ m

namespace FrontBound
variable (h : FrontBound m f) (w : PairZero f) (e : Equation n f) (b : Box n s f)
include h

theorem out (i j k d : ℕ) (big : m < i ∨ m < j ∨ m < k) : f i j k d = 0 := by
  by_contra ne
  have := h _ _ _ _ ne
  omega

theorem value (d x y z : ℕ) (big : m < d) : bracket f x d y z = f z y x d := by
  simp only [bracket,frontComm,backComm,h.out _ _ _ _ (Or.inl big),
    h.out _ _ _ _ (Or.inr (Or.inl big)),h.out _ _ _ _ (Or.inr (Or.inr big))]
  ring

include w

theorem symm (d i j k : ℕ) (big : m < d) : f i j k d = f j i k d := by
  have t := (pair_iff _).mp w i j k d
  rw [cross,both,both,h.out i j d k (by omega),h.out j i d k (by omega),
    h.out k d i j (by omega),h.out d k i j (by omega),
    h.out k d j i (by omega),h.out d k j i (by omega)] at t
  linear_combination t

include e b

theorem row (d k x a : ℕ) (big : m < d) :
    lowerSum (level (mid f d) k) a x =
      -(∑ i ∈ range a, bin a i * f k x i (a+d-i)) := by
  have u := move_all e b a k x d
  have z : jump a k (fun i j => f i j x d) = 0 :=
    jump_vanish fun i j _ => h.symm w d i j x big
  have v : jump a d (f k x) = -(∑ i ∈ range a, bin a i * f k x i (a+d-i)) := by
    rw [jump,← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [h.out k x (a+d-i) i (by omega)]
    ring
  rw [z,v,neg_jump a x,h.out k x d a (by omega)] at u
  change lowerSum (fun i j => f k i j d - f k j i d) a x = _
  linear_combination -u

theorem constant (big : m < D) (last : ∀ i j k d, f i j k d ≠ 0 → d ≤ D+1)
    (x y z : ℕ) : f x y z (D+1) = f (x+y+z) 0 0 (D+1) := by
  have t (k x y : ℕ) : f k x y (D+1) = f k y x (D+1) := by
    refine jump_detect (fun i j => f k i j (D+1)) (x+y) ?_ x y rfl
    intro a i _
    rw [neg_jump]
    change -lowerSum (level (mid f (D+1)) k) a i = 0
    rw [h.row w e b _ _ _ _ (by omega),neg_neg]
    apply sum_eq_zero
    intro r hr
    have := mem_range.mp hr
    rw [show f k i r (a+(D+1)-r)=0 from not_not.mp
      (fun ne => by have := last _ _ _ _ ne; omega),mul_zero]
  have p : SymMom (mid f D) (fun i j k => -f k j i (D+1)) := by
    constructor
    · intro i j k
      unfold mid between
      ring
    · intro i j k
      unfold mid between
      linear_combination h.symm w D k i j big - h.symm w D k j i big - h.symm w D j i k big
    · intro i j k
      exact congrArg Neg.neg (t k j i)
    · intro i j k
      exact congrArg Neg.neg (h.symm w (D+1) k j i (by omega))
    intro i j k
    rw [h.row w e b _ _ _ _ big,sum_range_succ]
    have l : (∑ r ∈ range i, bin (i+1) r * f k j r (i+1+D-r)) = 0 := by
      apply sum_eq_zero
      intro r hr
      have := mem_range.mp hr
      rw [show f k j r (i+1+D-r) = 0 from not_not.mp
        (fun ne => by have := last _ _ _ _ ne; omega),mul_zero]
    rw [l,show i+1+D-i=D+1 by omega]
    ring
  have u := p.classify z y x
  rw [show z+y+x=x+y+z by omega] at u
  exact neg_inj.mp u

end FrontBound

#print axioms TasakaFour.Column.Curvature.FrontBound.value
#print axioms TasakaFour.Column.Curvature.FrontBound.constant
end
end TasakaFour.Column.Curvature
