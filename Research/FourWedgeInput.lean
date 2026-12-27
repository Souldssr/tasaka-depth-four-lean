import FourShearOutput

/-!
# Alternating two inputs and cancelling the mixed sums

Write a lower sum as the action of a letter on another letter.
The term acting once on each letter is symmetric in the two inputs.
This lets us express the binary alternating transform without the
original column in the summands.
-/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions

def wedge (g : Slice) (x y : ℕ) :=
  -g x y - lowerSum g x y + lowerSum g y x

theorem neg_jump (x y : ℕ) (g : Slice) :
    jump x y g = -lowerSum (fun i j => g i j - g j i) x y := by
  rw [jump,lowerSum,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem wedge_two (g : Slice) (x y : ℕ) :
    wedge (fun i j => g i j - g j i) x y = two g x y - two g y x := by
  rw [wedge,two,two,neg_jump,neg_jump]
  ring

theorem lower_commute (F : Tensor) (x y a b : ℕ) :
    lowerSum (fun i j => lowerSum (F i j) y b) x a =
      lowerSum (fun u v => lowerSum (fun i j => F i j u v) x a) y b := by
  simp only [lowerSum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem two_wedge (F : Tensor) (x y a b : ℕ) :
    two (fun c d => wedge (fun i j => F i j c d) x y) a b =
      wedge (fun i j => two (F i j) a b) x y := by
  have v (x y : ℕ) : jump a b (fun c d => lowerSum (fun i j => F i j c d) x y) =
      lowerSum (fun i j => jump a b (F i j)) x y := by
    simp only [jump,lowerSum,← sum_sub_distrib,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  have add (g h : Slice) : jump a b (fun i j => g i j + h i j) =
      jump a b g + jump a b h := by
    rw [jump,jump,jump,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have neg (g : Slice) : jump a b (fun i j => -g i j) = -jump a b g := by
    rw [jump,jump,← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [two]
  simp only [wedge,add,jump_sub,neg,v,two]
  simp only [lowerSum,mul_add,sum_add_distrib]
  ring

def entry (f : Tensor) (x y a b : ℕ) :=
  lowerSum (fun i j => diffL f i j b y) x a +
  lowerSum (fun i j => between f i j a y) x b

def mix (f : Tensor) (x y a b : ℕ) :=
  lowerSum (fun i j => jump y b (diffR f i j)) x a +
  lowerSum (fun i j => jump y a (diffR f i j)) x b

theorem mix_eq (h : PairZero f) (x y a b : ℕ) :
    mix f x y a b = mix f y x a b := by
  have z (r u i j : ℕ) : jump r u (diffR f i j) =
      - lowerSum (both f i j) r u := by
    rw [neg_jump]
    have w : (fun c d => diffR f i j c d - diffR f i j d c) = both f i j := by
      funext c d
      rw [both_swap h]
      unfold both diffR
      ring
    rw [w]
  have w (x y a b : ℕ) : lowerSum (fun i j => jump y b (diffR f i j)) x a =
      lowerSum (fun i j => jump x a (diffR f i j)) y b := by
    have u (r v i j : ℕ) : jump r v (diffR f i j) =
        -lowerSum (fun s t => both f s t i j) r v := by
      have := z r v i j
      rwa [show both f i j = fun s t => both f s t i j from
        funext fun s => funext fun t => both_swap h i j s t] at this
    rw [show (fun i j => jump y b (diffR f i j)) =
          fun i j => -lowerSum (both f i j) y b from funext fun i => funext fun j => z y b i j,
      show (fun i j => jump x a (diffR f i j)) =
          fun i j => -lowerSum (fun c d => both f c d i j) x a from
            funext fun i => funext fun j => u x a i j]
    simpa only [lowerSum,mul_neg,sum_neg_distrib] using
      congrArg Neg.neg (lower_commute (both f) x y a b)
  rw [mix,mix,w x y a b,w x y b a,add_comm]

theorem input_eq (e : Equation n f) (hb : Box n s f) (x y a b : ℕ) :
    wedge (fun i j => diffR f i j a b) x y = entry f x y a b - entry f y x a b := by
  have k (u v : ℕ) : two (fun i j => f a b i j) u v = entry f u v a b := by
    have t := move_all e hb u a b v
    rw [neg_jump u a,neg_jump u b] at t
    unfold two entry diffL between
    linear_combination t
  exact (wedge_two (fun i j => f a b i j) x y).trans (by rw [k,k])

#print axioms TasakaFour.Column.Curvature.two_wedge
#print axioms TasakaFour.Column.Curvature.mix_eq
#print axioms TasakaFour.Column.Curvature.input_eq

end
end TasakaFour.Column.Curvature
