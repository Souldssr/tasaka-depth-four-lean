import FourGapRank

/-! # The two diagonals immediately below the last maximum

For total k+D with D-2 ≤ k ≤ D there is at most one unordered pair
of distinct entries that fits underneath D. The row with last input
zero consequently forces equality on that whole diagonal.
-/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
variable {A B C D : ℕ}

theorem rim_swap (hz : Vanishes (Z n) q) (p : Peaks q A B C D)
    (x y k : ℕ) (h : D ≤ k+2) :
    values q x y k D = values q x y D k := by
  have v : Band (values q x y) (k+D) k 0 := by
    intro i j e ij ne
    have b : j ≤ D := by
      by_contra bad
      have u : values q x y i j = 0 :=
        not_not.mp fun t => bad (p.val _ _ _ _ t).2.2.2
      have w : values q x y j i = 0 :=
        not_not.mp fun t => bad ((p.val _ _ _ _ t).2.2.1.trans (p.caps hz).2)
      exact ne (u.trans w.symm)
    omega
  apply v.initial _ k D rfl
  intro i hi
  rw [show i=0 by omega,Nat.sub_zero]
  exact last_initial (equation_of_column hz) (unbounded_box q) _ _ _

theorem rim_front (hz : Vanishes (Z n) q) (p : Peaks q A B C D)
    (b : B<D) (i j k : ℕ) (h : D ≤ k+2) :
    leftFace q D i j k = 0 := by
  rw [leftFace,rim_swap hz p i j k h,rim_swap hz p j i k h,sub_eq_zero]
  exact third_symm hz p b i j k

theorem rim_zero (hz : Vanishes (Z n) q) (p : Peaks q A B C D)
    (c : C<D) (i j k : ℕ) (h : D ≤ k+2) :
    values q i j k D = 0 := by
  rw [rim_swap hz p i j k h]
  exact not_not.mp fun ne => c.not_ge (p.val _ _ _ _ ne).2.2.1

theorem corner_zero (hz : Vanishes (Z n) q) (p : Peaks q A B C (D+1))
    (b : B<D) (i j : ℕ) : values q i j (D+1) (D+1) = 0 := by
  have e := before_eq hz p b (D+1) j i
  have a : lowerSum (before q D (D+1)) (j+1) i = 0 := by
    apply sum_eq_zero
    intro l _
    rw [before,rim_front hz p (by omega) _ _ _ (by omega),mul_zero]
  rw [a] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (neg_ne_zero.mpr (adjacent_ne _))

#print axioms TasakaFour.Column.Recovery.rim_swap
#print axioms TasakaFour.Column.Recovery.rim_front
#print axioms TasakaFour.Column.Recovery.corner_zero


end
end TasakaFour.Column.Recovery
