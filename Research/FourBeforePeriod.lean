import FourShortTie

/-!
# A two-slot gap forces a family of even period polynomials

With the second maximum below D-1, move a letter through the third
slot D-1. The only surviving term there has third slot D. This gives
a period polynomial for every value of the fourth slot.
-/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
variable {A B C D : ℕ}

def before (q : Rows n) (D t : ℕ) : Slice := fun i j => leftFace q t i j D

theorem before_skew (q : Rows n) (D t i j : ℕ) :
    before q D t i j = -before q D t j i := by unfold before leftFace; ring

section
variable (hz : Vanishes (Z n) q) (p : Peaks q A B C (D+1)) (gap : B<D)
include hz p gap

theorem before_eq (t a x : ℕ) :
    lowerSum (before q D t) (a+1) x =
      -bin (a+1) a * third q (D+1) x a t := by
  have z (u v i j : ℕ) (h : D ≤ v ∨ D+1 < i) : values q u v i j = 0 := by
    by_contra ne
    have := p.val _ _ _ _ ne
    have := (p.caps hz).2
    omega
  have h := move_all (equation_of_column hz) (unbounded_box q) (a+1) x D t
  have v : jump (a+1) t (fun i j => values q x D i j) = 0 :=
    jump_vanish fun i j _ => (z _ _ _ _ (by omega)).trans (z _ _ _ _ (by omega)).symm
  have g : jump (a+1) D (fun i j => values q x i j t) =
      -bin (a+1) a * third q (D+1) x a t := by
    rw [jump,sum_range_succ]
    have u : (∑ i ∈ Finset.range a, bin (a+1) i *
        (values q x (a+1+D-i) i t - values q x i (a+1+D-i) t)) = 0 := by
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      rw [z _ _ _ _ (by omega),z _ _ _ _ (by omega),sub_zero,mul_zero]
    rw [u,zero_add,show a+1+D-a=D+1 by omega,z x (D+1) a t (by omega),third]
    ring
  have l : jump (a+1) x (fun i j => values q i j D t) =
      -lowerSum (before q D t) (a+1) x := by
    rw [jump,lowerSum,← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    unfold before leftFace
    ring
  rw [z x D _ _ (by omega),v,g,l] at h
  linear_combination -h

theorem before_scale (t i j : ℕ) :
    bin (i+1) i * lowerSum (before q D t) (j+1) i =
      bin (j+1) j * lowerSum (before q D t) (i+1) j := by
  rw [before_eq hz p gap,before_eq hz p gap,third_symm hz p (by omega) i j t]
  ring

theorem before_period (t r : ℕ) (x y : ℚ) :
    let H := Period.form r (halves (before q D t))
    H x y = H (x-y) y + H x (x-y) :=
  Period.period (shift_sym (before_scale hz p gap t) (before_skew q D t) r) x y

theorem before_nonzero (x a t : ℕ) (h : third q (D+1) x a t ≠ 0) :
    ∃ i j, i+j=x+a+1 ∧ 3*i<j ∧ before q D t i j ≠ 0 := by
  have u : ∃ i j, i+j=x+a+1 ∧ before q D t i j ≠ 0 := by
    by_contra! bad
    have w := before_eq hz p gap t a x
    have l : lowerSum (before q D t) (a+1) x = 0 := by
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      rw [bad _ _ (by omega),mul_zero]
    rw [l] at w
    exact mul_ne_zero (neg_ne_zero.mpr (adjacent_ne a)) h w.symm
  obtain ⟨i,j,e,f,g⟩ := quarter_detect (before_skew q D t) (before_scale hz p gap t) u
  exact ⟨i,j,e,by omega,g⟩

end

#print axioms TasakaFour.Column.Recovery.before_eq
#print axioms TasakaFour.Column.Recovery.before_period
#print axioms TasakaFour.Column.Recovery.before_nonzero

end
end TasakaFour.Column.Recovery
