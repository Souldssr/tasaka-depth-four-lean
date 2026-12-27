import FourColumnBracket
import FourFar
import FourFringeLast

/-! # Four-letter brackets and the symmetric tensor square of the two-letter kernel

We work with a function on nonnegative indices extended by zero outside
its weight. The sum over the three pairings counts each unordered
partition into two ordered subsequences once.
-/
namespace TasakaFour.Column
noncomputable section
open Finset
variable {n m : ℕ} {q p : Tensor}

def LieZero (q : Tensor) : Prop := ∀ a b c d, bracket q a b c d = 0

structure PairTensor (p : Tensor) : Prop where
  sym : ∀ a b c d, p a b c d = p c d a b
  eqn : ∀ a b c d, two (fun x y => p a b x y) c d = 0

def weave (p : Tensor) : Tensor := fun a b c d => p a b c d + p a c b d + p a d b c

def extractPair (q : Tensor) : Tensor := fun a b c d =>
  -jump b a (fun i j => q i j c d)

structure CentralCuts (q : Tensor) : Prop where
  lm : ∀ i j a b, diffL q i j a b = between q i j a b
  mr : ∀ i j a b, between q i j a b = diffR q i j a b

theorem LieZero.central (h : LieZero q) (he : Equation n q) (hb : Box n m q) :
    CentralCuts q := by
  have front (x i j a : ℕ) : frontComm q x i j a = 0 := by
    have t := bracket_move he hb x i j a
    have z : jump a x (fun u v => doubleCut q u v i j) = 0 :=
      jump_vanish fun u v _ => sub_eq_zero.mp ((doubleCut_diff q u v i j).trans (h _ _ _ _))
    rw [z] at t
    unfold LieZero at h
    simpa only [h,jump,sub_self,mul_zero,sum_const_zero,add_zero] using t
  have back (x i j a : ℕ) : backComm q x i j a = 0 := by
    have e := h x i j a
    rw [bracket,front,zero_sub,neg_eq_zero] at e
    exact e
  constructor
  · intro i j a b
    unfold diffL between
    have e := front i j a b
    unfold frontComm at e
    linear_combination e
  · intro i j a b
    unfold between diffR
    have e := back i j b a
    unfold backComm at e
    linear_combination e

namespace CentralCuts

theorem lr (h : CentralCuts q) (i j a b : ℕ) :
    diffL q i j a b = diffR q i j a b := (h.lm _ _ _ _).trans (h.mr _ _ _ _)

theorem lieZero (h : CentralCuts q) : LieZero q := by
  intro x i j a
  have e := h.lm x i j a
  have f := h.mr x i a j
  unfold diffL between diffR at *
  unfold bracket frontComm backComm
  linear_combination e - f

theorem left_two (h : CentralCuts q) (he : Equation n q) (hb : Box n m q)
    (i j a b : ℕ) : two (diffL q i j) a b = 0 := by
  have z (i j : ℕ) : jump a i (fun u v => Triple.cut (triL q b) u v j) = 0 := by
    apply jump_vanish
    intro u v _
    have e := h.lm u v j b
    unfold diffL between at e
    unfold Triple.cut triL
    linear_combination e
  have e := outerL he hb a i j b
  rwa [z,z,add_zero,sub_zero] at e

theorem extract_eq (h : CentralCuts q) (he : Equation n q) (hb : Box n m q)
    (a b c d : ℕ) :
    extractPair q a b c d - extractPair q a b d c = diffL q c d a b := by
  have e := h.left_two he hb c d b a
  have u : diffL q c d = fun i j => q i j c d - q i j d c :=
    funext fun i => funext fun j => h.lr _ _ _ _
  unfold extractPair
  rw [two,u,jump_sub] at e
  rw [h.lr]
  unfold diffR
  dsimp only at e
  linear_combination -e

theorem extract_two (h : CentralCuts q) (he : Equation n q) (hb : Box n m q)
    (a b c d : ℕ) : two (fun x y => extractPair q a b x y) d c = 0 := by
  have first (a b c d : ℕ) : extractPair q a b c d =
      ∑ i ∈ range b, bin b i * diffL q i (b+a-i) c d := by
    unfold extractPair jump diffL
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have t : jump d c (fun x y => extractPair q a b x y) =
      ∑ i ∈ range b, bin b i * jump d c (diffL q i (b+a-i)) := by
    simp only [jump,first,← sum_sub_distrib,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  · rw [two,t,first,← sum_add_distrib]
    apply sum_eq_zero
    intro i _
    rw [← mul_add]
    exact mul_eq_zero_of_right _ (h.left_two he hb _ _ _ _)

theorem extract_sym (h : CentralCuts q) (he : Equation n q) (hb : Box n m q)
    (a b c d : ℕ) : extractPair q a b c d = extractPair q c d a b := by
  have z := h.extract_two he hb a b c d
  have j := jump_eq (a := d) (b := c) (f := fun i j => extractPair q a b i j)
    (h := fun i j => q i j a b) (fun i j _ => h.extract_eq he hb a b i j)
  rw [two,j] at z
  exact eq_neg_of_add_eq_zero_left z

end CentralCuts
end
end TasakaFour.Column
