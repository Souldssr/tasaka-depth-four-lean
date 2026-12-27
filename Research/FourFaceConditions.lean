import FourLastSym
import FourBracketPeriod

/-!
# Three faces at a tied maximum

Last transpositions on just the maximal first, second and last
slices suffice for the identities below. In particular the
maximal first slice is symmetric in its three remaining indices.
-/
namespace TasakaFour.Column
noncomputable section
open Finset
variable {n A : ℕ} {q : Tensor}

structure FaceConditions (n A : ℕ) (q : Tensor) : Prop where
  eq : Equation n q
  box : Box n (A+1) q
  first : ∀ a b c d, q a b c d ≠ 0 → a ≤ A
  fst : ∀ b c d, q A b c d = q A b d c
  snd : ∀ b c d, q b (A+1) c d = q b (A+1) d c
  last : ∀ b c d, q b c d (A+1) = q b c (A+1) d

namespace FaceConditions

variable (p : FaceConditions n A q)
include p

theorem top (i j k : ℕ) :
    two (fun a b => q A a b k) (i+1) j = bin (i+1) i * q i (A+1) j k := by
    rw [two_eq]
    by_cases ht : A+(i+1)+j+k=n
    · have h := front_boundary p.eq p.first i j k ht
      rwa [lower,pair_sym (g := fun a b => q A j a b) (fun _ _ _ => p.fst _ _ _),add_zero] at h
    · have z (a b : ℕ) (e : a+b=i+1+j) : q A a b k = 0 := by
        by_contra ne
        have := (p.box _ _ _ _ ne).1
        omega
      have t : q i (A+1) j k = 0 := by
        by_contra ne
        have := (p.box _ _ _ _ ne).1
        omega
      rw [z _ _ rfl,pair_sym (g := fun a b => q A a b k)
        (fun a b e => (z a b e).trans (z b a (by omega)).symm),t,mul_zero,add_zero]

theorem two_symmetric (i j k : ℕ) :
    two (fun a b => q A a b k) i j = two (fun a b => q A a b j) i k := by
  cases i with
  | zero =>
    have z (a b : ℕ) : q A a 0 b = 0 := by rw [p.fst,skip_zero p.eq p.box _ _ _ _ le_rfl]
    simp [two,jump,z]
  | succ i => rw [p.top,p.top,p.snd i j k]

theorem symmetric (i j k : ℕ) : q A i j k = q A j i k := by
  refine Mixed.detect_column (n := i+j+k) (q A) ?_ i j k rfl
  intro a b c _
  have r := p.two_symmetric a b c
  rw [two_eq,two_eq,p.fst] at r
  exact add_left_cancel r

theorem front (i j k : ℕ) : q A (i+1) j k = bin (i+1) i * q i (A+1) j k := by
  have h := p.top i j k
  rwa [two_eq,pair_sym (g := fun a b => q A a b k) (fun _ _ _ => p.symmetric _ _ _),
    add_zero] at h

theorem back (i j k : ℕ) : q i (A+1) j k = -jump j i (fun a b => q a b k (A+1)) := by
  have e := move_all p.eq p.box j i (A+1) k
  have z : jump j (A+1) (fun a b => q i a b k) = 0 := by
    apply jump_vanish
    intro a b ha
    have l (a b : ℕ) (ne : A+1<a ∨ A+1<b) : q i a b k = 0 := by
      by_contra t
      have := p.box _ _ _ _ t
      omega
    rw [l a b (by omega),l b a (by omega)]
  have g : (fun a b => q a b (A+1) k) = fun a b => q a b k (A+1) :=
    funext fun a => funext fun b => (p.last a b k).symm
  rw [p.snd i k j,g,z,jump_vanish (g := fun a b => q i (A+1) a b)
    (fun _ _ _ => p.snd _ _ _)] at e
  linear_combination e

theorem overlap (i j k : ℕ) :
    two (fun a b => q i a b (A+1)) j k = q i (A+1) j k := by
  have e := maximal_last_full p.eq p.box
    (fun _ _ _ _ ne => (p.box _ _ _ _ ne).2.2.2) p.last j k i
  unfold triL at e
  rw [two,p.back]
  linear_combination e

end FaceConditions
#print axioms TasakaFour.Column.FaceConditions.symmetric
#print axioms TasakaFour.Column.FaceConditions.front
#print axioms TasakaFour.Column.FaceConditions.back
#print axioms TasakaFour.Column.FaceConditions.overlap
end
end TasakaFour.Column
