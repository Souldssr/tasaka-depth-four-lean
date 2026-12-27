import FourOuter

/-!
# Evaluating right null vectors on Lie brackets

Write bracket q x i j k for the value of q on [[[x,i],j],k].
Moving a past [[x,i],j] relates an ordinary three-letter cut to
three strictly triangular sums of four-letter brackets. At the top
value x=m the sum on the first letter vanishes.
-/
namespace TasakaFour.Column
noncomputable section
open Finset

def frontComm (q : Tensor) (x i j a : ℕ) : ℚ :=
  q x i j a - q i x j a - q j x i a + q j i x a

def backComm (q : Tensor) (x i j a : ℕ) : ℚ :=
  q a x i j - q a i x j - q a j x i + q a j i x

def bracket (q : Tensor) (x i j a : ℕ) : ℚ :=
  frontComm q x i j a - backComm q x i j a

theorem frontComm_eq (q : Tensor) (x i j a : ℕ) :
    frontComm q x i j a = Triple.comm (triL q a) x i j := by
  unfold frontComm Triple.comm Triple.cut triL
  ring

theorem backComm_eq (q : Tensor) (x i j a : ℕ) :
    backComm q x i j a = Triple.comm (triR q a) x i j := by
  unfold backComm Triple.comm Triple.cut triR
  ring

def doubleCut (q : Tensor) (u v i j : ℕ) : ℚ :=
  q u v i j - q i u v j - q j u v i + q j i u v

theorem doubleCut_diff (q : Tensor) (u v i j : ℕ) :
    doubleCut q u v i j - doubleCut q v u i j = bracket q u v i j := by
  unfold doubleCut bracket frontComm backComm
  ring

theorem bracket_swap (q : Tensor) (x i j a : ℕ) :
    bracket q x i j a = -bracket q i x j a := by
  unfold bracket frontComm backComm
  ring

theorem bracket_cross (q : Tensor) (x i j a : ℕ) :
    bracket q x i j a - bracket q x i a j =
    bracket q a j x i - bracket q a j i x := by
  unfold bracket frontComm backComm
  ring

theorem bracket_rotate (q : Tensor) (x i j a : ℕ) :
    bracket q x i j a + bracket q i j x a + bracket q j x i a = 0 := by
  unfold bracket frontComm backComm
  ring

theorem bracket_last (q : Tensor) (x i j a : ℕ) :
    bracket q i j a x =
      bracket q x a i j - bracket q x a j i -
      bracket q x i j a + bracket q x j i a := by
  unfold bracket frontComm backComm
  ring

variable {q : Tensor} {n m : ℕ}

theorem bracket_bound (hb : Box n m q) (x i j a : ℕ)
    (ne : bracket q x i j a ≠ 0) :
    x+i+j+a=n ∧ x≤m ∧ i≤m ∧ j≤m ∧ a≤m := by
  by_contra bad
  have z (i j k l : ℕ) (h : i+j+k+l≠n ∨ m < i ∨ m < j ∨ m < k ∨ m < l) : q i j k l = 0 := by
    by_contra hq
    have := hb i j k l hq
    omega
  apply ne
  unfold bracket frontComm backComm
  rw [z x i j a (by omega),z i x j a (by omega), z j x i a (by omega),z j i x a (by omega),
    z a x i j (by omega),z a i x j (by omega),z a j x i (by omega),z a j i x (by omega)]
  ring

set_option maxHeartbeats 1200000 in
theorem bracket_move (he : Equation n q) (hb : Box n m q) (x i j a : ℕ) :
    frontComm q x i j a +
    jump a x (fun u v => doubleCut q u v i j) +
    jump a i (fun u v => bracket q x u v j) +
    jump a j (fun u v => bracket q x i u v) = 0 := by
  have e (a b c d : ℕ) :
      q b c d a = -(jump a b (fun i j => q i j c d) +
                   jump a c (fun i j => q b i j d) +
                   jump a d (fun i j => q b c i j)) := by
    linear_combination move_all he hb a b c d
  unfold frontComm
  rw [e a x i j,e a i x j,e a j x i,e a j i x]
  unfold jump
  simp only [← sum_add_distrib,← sum_neg_distrib,← sum_sub_distrib]
  apply sum_eq_zero
  intro u _
  unfold doubleCut bracket frontComm backComm
  ring

theorem bracket_top (he : Equation n q) (hb : Box n m q) (i j a : ℕ) :
    frontComm q m i j a = -jump a i (fun u v => bracket q m u v j) -
      jump a j (fun u v => bracket q m i u v) := by
  have z : jump a m (fun u v => doubleCut q u v i j) = 0 := by
    apply jump_vanish
    intro u v hu
    have l : bracket q u v i j = 0 := by
      by_contra ne
      have := bracket_bound hb _ _ _ _ ne
      omega
    exact sub_eq_zero.mp ((doubleCut_diff q u v i j).trans l)
  linear_combination bracket_move he hb m i j a - z

#print axioms TasakaFour.Column.bracket_move
#print axioms TasakaFour.Column.bracket_top
end
end TasakaFour.Column
