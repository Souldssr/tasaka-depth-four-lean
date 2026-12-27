import FourBoxRim

/-!
# A relation between the three intersections of the top faces

Moving a letter past (x,t,D) and (x,D,t) cancels the two outer
terms when t is one or two steps below D. This gives two rows
of the skew difference between the second and fourth faces.
-/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
variable {A B C D : ℕ}

def cornerForm (q : Tensor) (D x : ℕ) : Slice :=
  fun i j => q x i j D - q x D i j

section
variable {f : Tensor} (he : Equation n f) (hb : Box n D f)
  (hz : ∀ a b c, f a b c 0 = 0) (hd : 3 ≤ D)
include he hb hz hd

theorem corner_jump (x a t : ℕ) (ht : D≤t+2) :
    jump a t (cornerForm f D x) = 0 := by
  have r := top_two he hb hz hd
  have l := move_all he hb a x t D
  have h := move_all he hb a x D t
  have z (i j k d : ℕ) (hi : D < j ∨ D < k ∨ D < d) : f i j k d = 0 := by
    by_contra ne
    have := hb i j k d ne
    omega
  have u : jump a D (fun i j => f x t i j) = 0 :=
    jump_vanish fun i j _ => (z _ _ _ _ (by omega)).trans (z _ _ _ _ (by omega)).symm
  have v : jump a D (fun i j => f x i j t) = 0 :=
    jump_vanish fun i j _ => (z _ _ _ _ (by omega)).trans (z _ _ _ _ (by omega)).symm
  have w : (fun i j => f i j t D) = (fun i j => f i j D t) :=
    funext fun i => funext fun j => r.right i j _ _ (by omega)
  rw [r.mid x t D a (by omega),u,w] at l
  rw [v] at h
  have e : jump a t (cornerForm f D x) = jump a t (fun i j => f x i j D) -
      jump a t (fun i j => f x D i j) := by
    rw [jump,jump,jump,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold cornerForm
    ring
  rw [e]
  linear_combination l - h

theorem corner_skew (x t : ℕ) (ht : D≤t+1) (i : ℕ) :
    cornerForm f D x i t = cornerForm f D x t i := by
  induction e : D-t using Nat.strong_induction_on generalizing i t with
  | h k ih =>
    by_cases lt : D < t
    · have z (a b c d : ℕ) (l : D < b ∨ D < c ∨ D < d) : f a b c d = 0 := by
        by_contra ne
        have := hb a b c d ne
        omega
      rw [cornerForm,cornerForm,z _ _ _ _ (by omega),z _ _ _ _ (by omega),
        z x t i D (by omega),z x D t i (by omega)]
    have h := corner_jump he hb hz hd x (i+1) (t-1) (by omega)
    rw [jump,sum_range_succ] at h
    have u : (∑ j ∈ range i, bin (i+1) j *
        (cornerForm f D x (i+1+(t-1)-j) j - cornerForm f D x j (i+1+(t-1)-j))) = 0 := by
      apply sum_eq_zero
      intro j hj
      have := mem_range.mp hj
      let b := i+1+(t-1)-j
      have eq : cornerForm f D x j b = cornerForm f D x b j := by
        by_cases l : D < b
        · have z (a c d y : ℕ) (l : D < c ∨ D < d ∨ D < y) : f a c d y = 0 := by
            by_contra ne
            have := hb a c d y ne
            omega
          rw [cornerForm,cornerForm,z _ _ _ _ (by omega),z _ _ _ _ (by omega),
            z x b j D (by omega),z x D b j (by omega)]
        exact ih (D-b) (by unfold b at *; omega) b (by unfold b; omega) j rfl
      rw [eq,sub_self,mul_zero]
    rw [u,zero_add,show i+1+(t-1)-i=t by omega] at h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (adjacent_ne i))).symm

theorem corner_balance (x i : ℕ) : f x i D D + f x D D i = 2*f x D i D := by
  have e := corner_skew he hb hz hd x D (by omega) i
  unfold cornerForm at e
  linarith

end

#print axioms TasakaFour.Column.Recovery.corner_skew
#print axioms TasakaFour.Column.Recovery.corner_balance


end
end TasakaFour.Column.Recovery
