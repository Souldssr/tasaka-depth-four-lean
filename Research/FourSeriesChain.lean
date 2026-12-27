import FourSeriesMark

/-!
# Successive extraction of even period polynomials

A pair of arrays contains the unshifted and the moved slices. The
lowest remaining coefficient gives one period, whose entire contribution
can be subtracted before shortening the two arrays.
-/
namespace TasakaFour.Column.Series
noncomputable section
open Finset BrownThree Moments
open TasakaFour.SliceForm (Binary Hom Parity ZeroTrace slide)
variable {s n r k : ℕ} {p : Binary}

abbrev Family := ℕ → Binary

structure Chain (n m : ℕ) (Q V : Family) : Prop where
  hom : ∀ r ≤ m, Hom (2*(n+r)) (Q r)
  parity : ∀ r ≤ m, Parity (Q r)
  first : ∀ x y, V 0 x y = V 0 y x
  link : ∀ r < m, ∀ x y, V (r+1) x y - V (r+1) y x = x^2*y^2*Q r x y
  shift : ∀ r ≤ m, ∀ x y,
    2*rise 0 (Q r) x y = ∑ i ∈ range (r+1), atom i x * V (r-i) x y

def start (Q : Family) : Binary := fun x y => 4 * Q 0 x y

def tail (Q : Family) : Family := fun r x y => Q (r+1) x y - mark (r+1) (start Q) x y

def moveTail (Q V : Family) : Family := fun r x y =>
  V (r+1) x y - rise (r+1) (start Q) x y

variable {Q V : Family} {m : ℕ}

namespace Chain
variable (c : Chain n m Q V)
include c

theorem head_hom : Hom (2*n) (start Q) := (c.hom 0 (Nat.zero_le _)).scale 4

theorem head_sign : Parity (start Q) := by
  have a := c.parity 0 (Nat.zero_le _)
  constructor
  · intro x y; rw [start,start,a.even]
  intro x y
  rw [start,start,a.skew x y]
  ring

theorem initial (x y : ℚ) : V 0 x y = rise 0 (start Q) x y := by
  have h := c.shift 0 (Nat.zero_le _) x y
  rw [sum_range_one,atom_zero] at h
  unfold start
  rw [rise_scale]
  linear_combination -2 * h

theorem head_trace : ZeroTrace (start Q) := by
  apply first_period c.head_sign c.head_hom
  intro x y
  rw [← c.initial,← c.initial,c.first]

end Chain

namespace Chain
variable (c : Chain n (m+1) Q V)
include c

theorem shorten : Chain (n+1) m (tail Q) (moveTail Q V) := by
  constructor
  · intro r hr
    have u := c.hom (r+1) (by omega)
    have v := mark_hom c.head_hom (r+1)
    rw [show 2*(n+(r+1))=2*(n+1+r) by omega] at u
    rw [show 2*(r+1)+2*n=2*(n+1+r) by omega] at v
    exact u.sub v
  · intro r hr
    have u := c.parity (r+1) (by omega)
    have v := mark_parity c.head_sign (r+1)
    constructor
    · intro x y; rw [tail,tail,u.even,v.even]
    intro x y
    rw [tail,tail,u.skew x y,v.skew x y]
    ring
  · intro x y
    have a := period_rise c.head_sign c.head_trace 0 x y
    rw [mark_zero,start] at a
    rw [moveTail,moveTail]
    linear_combination c.link 0 (by omega) x y - a
  · intro r hr x y
    rw [moveTail,moveTail,tail]
    linear_combination c.link (r+1) (by omega) x y - period_rise c.head_sign c.head_trace (r+1) x y
  intro r hr x y
  unfold tail
  rw [rise_sub,mul_sub,c.shift (r+1) (by omega),rise_mark,← sum_sub_distrib,
    sum_range_succ,Nat.sub_self,c.initial,sub_self,add_zero]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [moveTail,show r+1-i=r-i+1 by omega,mul_sub]

end Chain

#print axioms TasakaFour.Column.Series.Chain.head_trace
#print axioms TasakaFour.Column.Series.Chain.shorten
end
end TasakaFour.Column.Series
