import FourClosedShear

/-!
# The first pair at a strict maximum

If the four-letter bracket is symmetric in its last two entries,
a maximum in the first two positions above both last positions
gives a three-letter kernel slice and binary kernel slices. Their
difference is symmetric, so the lower sums on the first difference
have a second symmetry, interchanging the input and the last letter.
-/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions
variable {P : Triple.Form} {m : ℕ}

structure Split (P : Triple.Form) : Prop where
  skew : ∀ i j k, P i j k = -P j i k
  commute : ∀ a x b, lowerSum (fun i j => P i j b) a x =
    lowerSum (fun i j => P i j a) b x

def cutFirst (f : Tensor) (m : ℕ) : Triple.Form := fun i j k => f m i j k - f i m j k

structure Head (f : Tensor) (m : ℕ) : Prop where
  full : Triple.Full (f m)
  lines : ∀ x a b, two (fun i j => f x m i j) a b = 0
  symmetric : ∀ x a b, cutFirst f m x a b = cutFirst f m x b a

theorem head (e : Equation n f) (b : Box n m f) (w : PairZero f)
    (r : ∀ i j k l, k ≥ m ∨ l ≥ m → f i j k l = 0) : Head f m := by
  have z (x y k l : ℕ) (h : m < x ∨ m < y) : f x y k l = 0 := by
    by_contra ne
    have := b _ _ _ _ ne
    omega
  constructor
  · intro a y d
    have t := move_all e b a m d y
    have v : jump a m (fun i j => f i j d y) = 0 :=
      jump_vanish fun i j h => (z _ _ _ _ (by omega)).trans (z _ _ _ _ (by omega)).symm
    rwa [v,add_zero] at t
  · intro x a d
    have t := move_all e b a x m d
    have v : jump a x (fun i j => f i j m d) = 0 :=
      jump_vanish fun i j _ => (r _ _ _ _ (by omega)).trans (r _ _ _ _ (by omega)).symm
    have u : jump a m (fun i j => f x i j d) = 0 := by
      apply jump_vanish
      intro i j h
      rcases (show m < i ∨ m < j by omega) with g|g
      · exact (z _ _ _ _ (by omega)).trans (r _ _ _ _ (by omega)).symm
      exact (r _ _ _ _ (by omega)).trans (z _ _ _ _ (by omega)).symm
    rw [v,u,add_zero,add_zero] at t
    exact t
  · intro x a d
    have h := both_swap w m x a d
    unfold both at h
    rw [r a d m x (by omega),r d a m x (by omega),r a d x m (by omega),r d a x m (by omega)] at h
    unfold cutFirst
    linarith

def lead (f : Tensor) (m : ℕ) : Triple.Form := fun i j k => f m i j k - f m j i k

namespace Head
variable (p : Head f m)
include p

theorem identity (a x b : ℕ) :
    cutFirst f m x b a = lowerSum (fun i j => lead f m i j b) a x := by
  have t := p.full a b x
  have u := p.lines x a b
  have h : jump a b (f m x) = jump a b (fun i j => f x m i j) := by
    apply jump_eq
    intro i j _
    have := p.symmetric x i j
    unfold cutFirst at this
    linarith
  rw [h,neg_jump a x] at t
  unfold two at u
  unfold lead cutFirst
  linear_combination t - u

theorem split : Split (lead f m) :=
  ⟨fun _ _ _ => by unfold lead; ring,fun a x b => by
    rw [← p.identity,← p.identity,p.symmetric]⟩

theorem zero (h : ∀ i j k, lead f m i j k = 0) (i j k : ℕ) :
    f m i j k = 0 ∧ f i m j k = 0 := by
  have u := p.full.first (fun a b c => sub_eq_zero.mp (h a b c))
  have e := p.identity k i j
  simp only [lowerSum,h,mul_zero,sum_const_zero,cutFirst,u] at e
  exact ⟨u _ _ _,by linarith⟩

end Head

#print axioms TasakaFour.Column.Curvature.head
#print axioms TasakaFour.Column.Curvature.Head.split
#print axioms TasakaFour.Column.Curvature.Head.zero

end
end TasakaFour.Column.Curvature
