import FourPrefixPeaks

/-!
# Splitting off a pair tensor from binary first differences

This only uses the double bracket and the binary test on the first
difference. No vanishing condition on a three-letter commutator is needed.
-/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions

def BinaryLeft (f : Tensor) : Prop := ∀ i j a b, two (diffL f i j) a b = 0

def residual (f : Tensor) : Tensor := fun i j k d =>
  f i j k d - weave (extractPair f) i j k d

namespace BinaryLeft
variable (h : BinaryLeft f)

theorem integral (f : Tensor) (a b c d : ℕ) :
    extractPair f a b c d = lowerSum (fun i j => diffL f i j c d) b a := by
  rw [extractPair,neg_jump,neg_neg]
  rfl

include h

theorem diff (w : PairZero f) (a b c d : ℕ) :
    extractPair f a b c d - extractPair f a b d c = diffL f c d a b := by
  rw [integral,integral,show diffL f c d a b = -jump b a (diffL f c d) from
    eq_neg_of_add_eq_zero_left (h c d b a),neg_jump,neg_neg]
  simp only [lowerSum,← sum_sub_distrib,← mul_sub,(pairZero_iff _).mp w]

theorem twice (a b c d : ℕ) :
    extractPair f a b c d = lowerSum (fun i j => lowerSum (both f i j) d c) b a := by
  rw [integral]
  apply sum_congr rfl
  intro i _
  have e := h i (b+a-i) d c
  rw [two,neg_jump,← sub_eq_add_neg,sub_eq_zero] at e
  exact congrArg (bin b i * ·) e

theorem tensor (w : PairZero f) : PairTensor (extractPair f) := by
  have v (a b c d : ℕ) : extractPair f a b c d = extractPair f c d a b := by
    rw [h.twice,lower_commute,h.twice c]
    have t (u v : ℕ) : (fun i j => both f i j u v) = both f u v :=
      funext fun i => funext fun j => both_swap w _ _ _ _
    simp only [t]
  refine ⟨v,?_⟩
  intro a b c d
  rw [two,neg_jump,show (fun i j => extractPair f a b i j - extractPair f a b j i) =
      (fun i j => diffL f i j a b) from funext fun i => funext fun j => h.diff w _ _ _ _,
    v a b d c,integral,add_neg_cancel]

theorem symmetric (w : PairZero f) : PrefixSym (residual f) := by
  intro i j a b
  have v := ((h.tensor w).left i j a b).trans (h.diff w a b i j)
  unfold diffL at v
  unfold residual
  linear_combination -v

theorem eqn (w : PairZero f) (e : Equation n f) : Equation n (residual f) := by
  intro a b c d ht
  have v := e a b c d ht
  have y := (h.tensor w).equation n a b c d ht
  simp only [residual,pair,mul_sub,sum_sub_distrib] at v y ⊢
  linear_combination v - y

theorem keep (w : PairZero f) (i j k d : ℕ) :
    bracket (residual f) i j k d = bracket f i j k d := by
  have v := (h.tensor w).central.lieZero i j k d
  unfold bracket frontComm backComm at v ⊢
  unfold residual
  linear_combination -v

omit h in
theorem box (b : Box n s f) : Box n n (residual f) := by
  intro a u c d ne
  suffices a+u+c+d=n by omega
  by_contra z
  apply ne
  have r (x y i j : ℕ) (hz : x+y+i+j≠n) : extractPair f x y i j = 0 :=
    not_not.mp fun e => hz (extractPair_support b _ _ _ _ e)
  have v : f a u c d = 0 := not_not.mp fun e => z (b _ _ _ _ e).1
  rw [residual,v,weave,r a u c d z,r a c u d (by omega),r a d u c (by omega)]
  norm_num

omit h in
theorem unique {p : Tensor} (u : PairTensor p)
    (v : PrefixSym (fun a b c d => f a b c d - weave p a b c d)) : p = extractPair f := by
  conv_lhs => rw [← u.extract_weave]
  funext a b c d
  rw [extractPair,extractPair]
  congr 1
  apply jump_eq
  intro i j _
  have t := v i j c d
  dsimp only at t
  linear_combination -t

end BinaryLeft

#print axioms TasakaFour.Column.Curvature.BinaryLeft.tensor
#print axioms TasakaFour.Column.Curvature.BinaryLeft.symmetric
#print axioms TasakaFour.Column.Curvature.BinaryLeft.eqn
#print axioms TasakaFour.Column.Curvature.BinaryLeft.keep
#print axioms TasakaFour.Column.Curvature.BinaryLeft.unique

end
end TasakaFour.Column.Curvature
