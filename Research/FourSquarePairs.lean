import FourSquareSymmetry

/-! # From two alternating pairs to two unordered pairs -/
namespace TasakaFour.Column.Square
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series
variable {n b r a i j k l : ℕ} {F G : Tensor} {P : Triple.Form}

def law (R : Q4) : Prop :=
  (∀ p q r s, R p q r s = -R q p r s) ∧
  (∀ p q r s, R p q r s = R r s p q) ∧
  (∀ p q r s, R p q r s + R q r p s + R r p q s = 0)

theorem four_law (h : System n F) (d b : ℕ) : law (four d (tensor F b)) := by
  refine ⟨?_,?_,?_⟩
  · intro p q r s
    rw [four_front]
    have t : (fun i j k l => tensor F b j i k l) =
        fun i j k l => -tensor F b i j k l := by
      funext i j k l
      rw [skew h b j i]
    rw [t]
    simp only [four,tri,pile,neg_mul,sum_neg_distrib]
  · intro p q r s
    rw [four_back,four_front,four_second]
    have e : (fun i j k l => tensor F b k l i j) = tensor F b := by
      funext i j k l
      rw [exchange]
    rw [e]
  intro p q r s
  conv_lhs =>
    arg 1
    arg 2
    rw [four_second,four_front]
  conv_lhs =>
    arg 2
    rw [four_front,four_second]
  have add (U V : Tensor) : four d U p q r s + four d V p q r s =
      four d (fun i j k l => U i j k l + V i j k l) p q r s := by
    simp only [four,tri,pile,add_mul,sum_add_distrib]
  rw [add,add]
  simp only [four,tri,pile,bianchi h,zero_mul,sum_const_zero]

def matchPair (R : Q4) : Q4 := fun p q r s => (R p r q s + R p s q r)/3

namespace law
variable {R : Q4} (h : law R)
include h

theorem left (p q r s : ℚ) : matchPair R p q r s = matchPair R q p r s := by
  rw [matchPair,matchPair,h.2.1 p r,h.2.1 p s,add_comm]

theorem flip (p q r s : ℚ) : matchPair R p q r s = matchPair R r s p q := by
  have t (i j k l : ℚ) : R i j k l = R j i l k := by
    rw [h.1,h.2.1 j i,h.1 k l,neg_neg,h.2.1 l k]
  rw [matchPair,matchPair,t p r,t p s,h.2.1 s p]

theorem recover (p q r s : ℚ) :
    matchPair R p q r s - matchPair R p s r q = R p r q s := by
  have z (i j k l : ℚ) : R i j k l = -R i j l k := by
    rw [h.2.1,h.1 k l,h.2.1 l k]
  rw [matchPair,matchPair,z p r s q,z p q s r,h.2.1 p s,h.1 p r]
  linear_combination (1/3:ℚ) * h.2.2 p q r s

end law

#print axioms TasakaFour.Column.Square.four_law
#print axioms TasakaFour.Column.Square.law.recover
end
end TasakaFour.Column.Square
