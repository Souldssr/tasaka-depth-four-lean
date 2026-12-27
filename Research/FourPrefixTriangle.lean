import FourTriGradient
import FourMarkedFace

/-!
# Prefix symmetry and the highest three-letter slice

The middle difference satisfies triangular Jacobi at every fixed
last letter. Its top level controls the first difference of a
three-letter null vector.
-/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {m : ℕ}

def PrefixSym (f : Tensor) : Prop := ∀ i j k d, f i j k d = f j i k d

def mid (f : Tensor) (d : ℕ) : Triple.Form := fun i j k => between f i j k d

namespace PrefixSym
variable (h : PrefixSym f)
include h

theorem full (e : Equation n f) (b : Box n s f) (k : ℕ) : Triple.Full (f k) := by
  intro a d i
  have u := move_all e b a k i d
  rwa [jump_vanish (g:=fun x y => f x y i d) (fun x y _ => h x y i d),add_zero] at u

theorem line (e : Equation n f) (b : Box n s f) (a x y d : ℕ) :
    lowerSum (level (mid f d) y) a x = two (f y x) a d := by
  have u := h.full e b y a d x
  rw [neg_jump a x] at u
  unfold two
  change lowerSum (fun i j => f y i j d - f y j i d) a x = _
  linear_combination -u

theorem tri (e : Equation n f) (b : Box n s f) (d : ℕ) : TriJac (n-d) (mid f d) := by
  constructor
  · intro i j k ne
    by_contra bad
    have z (u v : ℕ) (t : u+v=i+j) : f k u v d = 0 := by
      by_contra nz
      have := (b _ _ _ _ nz).1
      omega
    exact ne (by rw [mid,between,z i j rfl,z j i (by omega),sub_zero])
  · intro i j k
    unfold mid between
    ring
  · intro i j k
    unfold mid between
    linear_combination h k i j d - h k j i d - h j i k d
  intro a x y _
  have eq : lowerSum (level (mid f d) y) a x = lowerSum (level (mid f d) x) a y := by
    rw [h.line e b,h.line e b,show f y x = f x y from funext fun k => funext fun r => h y x k r]
  simpa only [lowerSum,level,mul_sub,sum_sub_distrib] using sub_eq_zero.mpr eq

theorem cap (d : ℕ) (u : ∀ i j k r, f i j k r ≠ 0 → i ≤ m ∧ k ≤ m) :
    capped m (mid f d) := by
  intro i j k v
  have z (a b : ℕ) (r : m<a ∨ m<b) : f k a b d = 0 := by
    rw [h]
    by_contra ne
    have := u _ _ _ _ ne
    omega
  rw [mid,between,z i j v,z j i (by omega),sub_zero]

theorem top (e : Equation n f) (b : Box n s f)
    (u : ∀ i j k d, f i j k d ≠ 0 → i ≤ m ∧ k ≤ m) :
    ∀ i j d, f m i j d = 0 := by
  apply (h.full e b m).first
  intro i j d
  exact sub_eq_zero.mp ((h.tri e b d).top_zero (h.cap d u) i j)

theorem next (e : Equation n f) (b : Box n s f)
    (u : ∀ i j k d, f i j k d ≠ 0 → i ≤ m ∧ k ≤ m+1) (d i j : ℕ) :
    lowerSum (fun x y => lead f m x y d) (i+1) j = bin (i+1) i * f i j (m+1) d := by
  have v := (h.tri e b d).below
    (h.cap d (m:=m+1) (fun a b c r ne => by have := u a b c r ne; omega)) i j
  have z : f j (m+1) i d = 0 := by
    rw [h]
    by_contra bad
    have := u _ _ _ _ bad
    omega
  rw [mid,between,z,sub_zero,h j i] at v
  exact v

end PrefixSym

#print axioms TasakaFour.Column.Curvature.PrefixSym.tri
#print axioms TasakaFour.Column.Curvature.PrefixSym.top
#print axioms TasakaFour.Column.Curvature.PrefixSym.next

end
end TasakaFour.Column.Curvature
