import FourOutside

/-!
# Two families of coordinates on an isolated last face

Put l = max(0,n+2-2D). On a fixed diagonal i+j=S of the
first difference, the small missing indices form a band of at
most min(y,S-D)+1 terms. After recovering that difference the
entire last face is symmetric, so only sorted entries are needed.
-/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
variable {A B C D : ℕ}

def cutIndex (n D : ℕ) := n+2-2*D

def FrontRead (q : Rows n) (D : ℕ) : Prop :=
  ∀ i j k, i+j+k+D=n → i<j → cutIndex n D ≤ j →
    (cutIndex n D ≤ i ∨ i+2*j+2 ≤ 2*D) → leftFace q D i j k = 0

def SortRead (q : Rows n) (D : ℕ) : Prop :=
  ∀ i j k, i+j+k+D=n → i ≤ j → j ≤ k → cutIndex n D ≤ j → values q i j k D = 0

namespace Isolated
variable (p : Isolated q A B C D) (u : FrontRead q D) (z : PanelsZero q D)
include p u z

theorem band_limits (i j k : ℕ) (ij : i<j) (ne : leftFace q D i j k ≠ 0) :
    D ≤ i+j ∧ i+j-D+1 ≤ i ∧ i ≤ i+j-D+1 + min k (i+j-D) := by
  have e : i+j+k+D=n := by have := p.limits; have := left_wt q D i j k ne; omega
  have b : j<D := by
    by_contra! bd
    exact ne (by rw [leftFace,p.early z i j k bd,sub_self])
  have hi : i < n+2-2*D := by
    by_contra! ge
    exact ne (u i j k e ij (by unfold cutIndex; omega) (Or.inl ge))
  have l : 2*D < i+2*j+2 := by
    by_contra! le
    by_cases t : n+2-2*D ≤ j
    · exact ne (u i j k e ij t (Or.inr le))
    exact ne (p.left_rim i j k e (by omega) (by omega) (by omega))
  omega

theorem front_zero (k i j : ℕ) : leftFace q D i j k = 0 := by
  induction k using Nat.strong_induction_on generalizing i j with
  | h k ih =>
    by_contra ne
    let S := i+j
    let f : Slice := fun a b => values q a b k D
    have h : D ≤ S := by
      unfold S
      rcases lt_trichotomy i j with lt|rfl|lt
      · exact (p.band_limits u z i j k lt ne).1
      · exact (ne (by rw [leftFace,sub_self])).elim
      have w : leftFace q D j i k ≠ 0 := by rw [left_sk]; exact neg_ne_zero.mpr ne
      have := (p.band_limits u z j i k lt w).1
      omega
    have b : Band f S (S-D+1) (min k (S-D)) := by
      intro a b wt lt v
      have w := (p.band_limits u z a b k lt (sub_ne_zero.mpr v)).2
      rwa [wt] at w
    apply ne
    apply sub_eq_zero.mpr
    apply b.initial _ i j rfl
    intro x hx
    have a := p.outside z (a:=S-x) (x:=x) (y:=k) (by omega) (by omega) ih
    rwa [show S-x+x=S by omega] at a

theorem third_zero (x y a : ℕ) : third q D x y a = 0 := by
  simp only [p.third_eq z,lowerSum,level,p.front_zero u z,mul_zero,sum_const_zero,add_zero]

theorem visible : ∃ i j k, i+j+k+D=n ∧ i≤j ∧ j≤k ∧ cutIndex n D ≤ j ∧
    values q i j k D ≠ 0 := by
  have c : C<D := by
    have := (p.caps p.hz).2
    by_contra! le
    obtain ⟨v,h,hc⟩ := p.third
    have e := p.third_zero u z v.a v.b v.d
    rw [third,show D=v.c by omega,values_at] at e
    exact h e
  have l : edgeRead (leftFace q D) := fun _ _ _ _ _ => p.front_zero u z _ _ _
  have r : edgeRead (rightFace q D) := by
    intro i j k _ _
    have h := p.comm_zero z i j k
    rwa [comm_split,p.front_zero u z,zero_add] at h
  obtain ⟨i,j,k,ij,jk,ne⟩ := sorted_last p.hz p.toPeaks c l r
  have e := (p.box i j k D ne).1
  refine ⟨i,j,k,e,ij,jk,?_,ne⟩
  have := p.large
  unfold cutIndex
  by_contra! bad
  exact ne ((p.last_rim i j k e (by omega) (by omega) (by omega)).trans (p.third_zero u z _ _ _))

theorem excluded (h : SortRead q D) : False := by
  obtain ⟨i,j,k,e,a,b,c,v⟩ := p.visible u z
  exact v (h i j k e a b c)

end Isolated

#print axioms TasakaFour.Column.Recovery.Isolated.front_zero
#print axioms TasakaFour.Column.Recovery.Isolated.excluded


end
end TasakaFour.Column.Recovery
