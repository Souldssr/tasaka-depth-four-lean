import FourFaceRead

/-! # At a binary face the remaining datum is a symmetric triple -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {m : ℕ}

structure SimpleFace (f : Tensor) (m : ℕ) : Prop where
  triple : Triple.Full (f m)
  lines : ∀ x a b, two (transit f m x) a b = 0
  across : ∀ x y t, f x y m t = f m x y t + transit f m x y t + transit f m y x t
  tail : ∀ x y z, f x y z m = f x y m z + transit f m z x y - outside f m z y x
  front : ∀ x y z, outside f m x y z = outside f m y x z
  back : ∀ x y z, outside f m x y z = outside f m x z y
  short : ∀ x y z, m ≤ x+2 → transit f m x y z = 0 ∧ outside f m x y z = 0

theorem top_triple (e : Equation n f) (b : Box n m f) : Triple.Full (f m) := by
  intro a y d
  have h := move_all e b a m d y
  have z (i j : ℕ) (bad : m < i ∨ m < j) : f i j d y = 0 :=
    not_not.mp fun ne => by have := b _ _ _ _ ne; omega
  have v : jump a m (fun i j => f i j d y) = 0 :=
    jump_vanish fun i j h => (z _ _ (by omega)).trans (z _ _ (by omega)).symm
  rwa [v,add_zero] at h

theorem simple_of_zero (e : Vanishes (Z n) q) (b : Box n m (values q))
    (w : PairZero (values q)) (hm : 3 ≤ m)
    (z : ∀ i j k, face (values q) m i j k = 0) : SimpleFace (values q) m := by
  have a := equation_of_column e
  have h (x y t : ℕ) : shiftCost (face (values q) m) x y t = 0 := by
    simp [shiftCost,level,lowerSum,z]
  have v (x y t : ℕ) := third_eq a b w x y t
  simp only [h,sub_zero] at v
  have u (x y r : ℕ) := fourth_eq a b w x y r
  simp only [h,sub_zero,← v] at u
  refine ⟨top_triple a b,?_,v,u,(face_zero_iff w m).mp z,
    fun i j k => w m i j k,?_⟩
  · intro x r y
    have t := head_shear a b w x r y
    simp only [shear,halfK,Mixed.tilt,pair,z,zero_div,mul_zero,sum_const_zero,sub_zero,
      lowerSum] at t
    unfold two diffL jump at t
    unfold two transit jump
    simp only [mul_sub] at t ⊢
    simp only [sum_sub_distrib] at t ⊢
    linear_combination -t
  intro x y r l
  have t := top_two a b (end_zero e) hm
  have d (y r : ℕ) : transit (values q) m x y r = 0 :=
    sub_eq_zero.mpr (t.left x m y r (by omega))
  have c := u r y x
  rw [d,t.right r y x m (by omega)] at c
  exact ⟨d y r,by linarith⟩

theorem simple_of_binary (e : Vanishes (Z n) q) (b : Box n m (values q))
    (w : PairZero (values q)) (hm : 3 ≤ m) (u : FaceRead q)
    (h : headBinary (values q) m) : SimpleFace (values q) m :=
  simple_of_zero e b w hm ((read_binary e b w hm u).mp h)

#print axioms TasakaFour.Column.Curvature.top_triple
#print axioms TasakaFour.Column.Curvature.simple_of_zero
#print axioms TasakaFour.Column.Curvature.simple_of_binary
end
end TasakaFour.Column.Curvature
