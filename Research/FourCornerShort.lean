import FourCorner
import FourOutside

/-!
# The smaller corner under a symmetric third face

At each fixed first index, the second face is a binary right
null vector. A nonzero coefficient at its last column forces
a short first index by the initial Pascal moments.
-/
namespace TasakaFour.Column.Recovery
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n}
open FaceConditions
variable {s m : ℕ} {F : Triple.Form}
variable {A B C D : ℕ}

theorem two_short {f : Slice} (eq : ∀ a b, two f a b = 0)
    (cap : ∀ a b, f a b ≠ 0 → a ≤ D ∧ b ≤ D)
    {i : ℕ} (hi : f i D ≠ 0) : 3*i+3 ≤ D := by
  have z (a b : ℕ) (l : D ≤ a) : f a b = 0 := by
    have h := eq b a
    have v : jump b a f = 0 := by
      apply jump_vanish
      intro y x hy
      have u : f x y = 0 := not_not.mp fun ne => hy.not_ge (le_trans (cap _ _ ne).2 l)
      have w : f y x = 0 := not_not.mp fun ne => hy.not_ge (le_trans (cap _ _ ne).1 l)
      rw [u,w]
    rwa [two,v,add_zero] at h
  by_contra! small
  have di : i < D := lt_of_not_ge (fun h => hi (z _ _ h))
  have bd : Band f (i+D) i i := by
    intro a b e lt ne
    have hb : b ≤ D := by
      by_cases v : f a b=0
      · exact (cap b a (fun u => ne (v.trans u.symm))).1
      exact (cap a b v).2
    omega
  have t : ∀ k, k ≤ i → pair (i+D-k) (i+D) f = 0 := by
    intro k hk
    have h := eq (i+D-k) k
    rwa [two_eq,z _ _ (by omega),zero_add,show i+D-k+k=i+D by omega] at h
  exact hi ((bd.initial t i D rfl).trans (z D i le_rfl))

structure TiedTop (q : Rows n) (D : ℕ) : Prop where
  hz : Vanishes (Z n) q
  box : Box n D (values q)
  large : 3 ≤ D
  even : ThirdEven q D

namespace TiedTop
variable (p : TiedTop q D)
include p

theorem binary (x a b : ℕ) :
    two (fun i j => values q x D i j) a b = 0 := by
  have e := move_all (equation_of_column p.hz) p.box a x D b
  have u : jump a x (fun i j => values q i j D b) = 0 :=
    jump_vanish fun i j _ => p.even i j b
  have v : jump a D (fun i j => values q x i j b) = 0 := by
    have z (i j : ℕ) (h : D < i ∨ D<j) : values q x i j b = 0 := by
      by_contra ne
      have := p.box x i j b ne
      omega
    apply jump_vanish
    intro i j _
    rw [z _ _ (by omega),z _ _ (by omega)]
  rwa [u,v,add_zero,add_zero] at e

theorem high_zero (x i : ℕ) : values q x D D i = 0 := by
  have h := p.binary x i D
  have z (i j : ℕ) (l : D < i ∨ D<j) : values q x D i j = 0 := by
    by_contra ne
    have := p.box x D i j ne
    omega
  have v : jump i D (fun a b => values q x D a b) = 0 :=
    jump_vanish fun a b _ => (z _ _ (by omega)).trans (z _ _ (by omega)).symm
  rwa [two,v,add_zero] at h

theorem twice (x i : ℕ) : values q x i D D = 2*values q x D i D := by
  have h := corner_balance (equation_of_column p.hz) p.box (end_zero p.hz) p.large x i
  rwa [p.high_zero,add_zero] at h

theorem reflect (x i : ℕ) : values q x D i D = values q i D x D := by
  have e : values q x i D D = values q i x D D := p.even x i D
  rw [p.twice,p.twice] at e
  linarith

theorem small (x i : ℕ) (ne : values q x D i D ≠ 0) :
    x+i+2*D=n ∧ 3*x+3≤D ∧ 3*i+3≤D := by
  have v (a b : ℕ) (h : values q a D b D ≠ 0) : 3*b+3 ≤ D := by
    refine two_short (p.binary a) ?_ h
    intro i j u
    exact (p.box a D i j u).2.2.2
  exact ⟨by have := (p.box _ _ _ _ ne).1; omega,v i x (by rwa [p.reflect]),v x i ne⟩

end TiedTop

#print axioms TasakaFour.Column.Recovery.two_short
#print axioms TasakaFour.Column.Recovery.TiedTop.binary
#print axioms TasakaFour.Column.Recovery.TiedTop.small


end
end TasakaFour.Column.Recovery
