import FourPrefixResidual

/-!
# The first nonzero row of a prefix-symmetric functional

The lower cutoff in the first slot propagates to the first three
slots, and the last slot starts one place later.
-/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {l : ℕ} {P : Triple.Form}

theorem reflect_at (p : TriJac s P) (lo : ∀ i j k, i<l → P i j k = 0) (x y : ℕ) :
    P l (x+1) y = P l (y+1) x := by
  have e (x y : ℕ) : lowerSum (level P y) (l+1) x = bin (l+1) l * P l (x+1) y := by
    rw [lowerSum,sum_range_succ]
    have z : ∑ u ∈ range l, bin (l+1) u * level P y u (l+1+x-u) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [level,lo _ _ _ (mem_range.mp hi),mul_zero]
    rw [z,zero_add,show l+1+x-l=x+1 by omega]
    rfl
  have v := p.move (l+1) x y
  rw [e,e] at v
  exact mul_left_cancel₀ (adjacent_ne _) v

def FloorAt (f : Tensor) (l : ℕ) : Prop := ∀ a b c d, a<l → f a b c d = 0

namespace FloorAt
variable (u : FloorAt f l) (h : PrefixSym f) (e : Equation n f) (b : Box n s f)
include u h e b

theorem third (i j k d : ℕ) (v : k<l) : f i j k d = 0 := by
  induction k using Nat.strong_induction_on generalizing i j with
  | h k ih =>
    have r (x y : ℕ) : f x (y+1) k d = f (x+1) y k d := by
      have low (a c t : ℕ) (w : a<k) : mid f d a c t = 0 := by
        rw [mid,between,h t a,u _ _ _ _ (by omega),ih a w t c (by omega),sub_zero]
      have z := reflect_at (h.tri e b d) low x y
      rw [mid,mid,between,between,h y k,u _ _ _ _ v,h x k,u _ _ _ _ v,h y (x+1)] at z
      linarith
    induction j generalizing i with
    | zero => rw [h,u _ _ _ _ (by omega)]
    | succ j step => rw [r,step]

theorem low (i j k d : ℕ) (v : i<l ∨ j<l ∨ k<l) : f i j k d = 0 := by
  rcases v with v|v|v
  · exact u _ _ _ _ v
  · rw [h,u _ _ _ _ v]
  exact u.third h e b _ _ _ _ v

theorem last (i j k d : ℕ) (v : d≤l) : f i j k d = 0 := by
  induction d using Nat.strong_induction_on generalizing j k with
  | h d ih =>
    have a : jump d j (fun x y => f i x y k) = 0 := by
      apply jump_low
      intro x hx
      rw [u.low h e b _ _ _ _ (by omega),u.low h e b i x _ _ (by omega)]
    have c : jump d k (f i j) = 0 := by
      apply jump_low
      intro x hx
      rw [ih x hx _ _ (by omega),u.low h e b i j x _ (by omega)]
    have t := h.full e b i d k j
    rwa [a,c,add_zero,add_zero] at t

theorem reflect (x y d : ℕ) :
    f l x (y+1) d - f x (y+1) l d = f l y (x+1) d - f y (x+1) l d := by
  have low (a c t : ℕ) (w : a<l) : mid f d a c t = 0 := by
    rw [mid,between,u.low h e b t a _ _ (by omega),u.low h e b t c a _ (by omega),sub_zero]
  have w := reflect_at (h.tri e b d) low y x
  rwa [mid,mid,between,between,h x l,h y l] at w

theorem lead (x y z : ℕ) :
    f x y z (l+1) =
      bin (l+1) l * (f l x (y+1) z - f x (y+1) l z + f x y l (z+1)) := by
  have a := h.full e b x (l+1) z y
  have t (v t : ℕ) : jump (l+1) v (fun i j => f x i j t) =
      bin (l+1) l * (f x (v+1) l t - f l x (v+1) t) := by
    rw [jump,sum_range_succ]
    have r : ∑ i ∈ range l, bin (l+1) i * (f x (l+1+v-i) i t - f x i (l+1+v-i) t) = 0 := by
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      rw [u.third h e b _ _ _ _ this,h x i,u _ _ _ _ this,sub_zero,mul_zero]
    rw [r,zero_add,show l+1+v-l=v+1 by omega,h x l]
  have g : jump (l+1) z (f x y) = -bin (l+1) l * f x y l (z+1) := by
    rw [jump,sum_range_succ]
    have r : ∑ i ∈ range l, bin (l+1) i * (f x y (l+1+z-i) i - f x y i (l+1+z-i)) = 0 := by
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      rw [u.last h e b _ _ _ _ (by omega),u.third h e b _ _ _ _ this,sub_zero,mul_zero]
    rw [r,zero_add,show l+1+z-l=z+1 by omega,u.last h e b _ _ _ _ le_rfl]
    ring
  rw [t,g] at a
  linear_combination a

end FloorAt

#print axioms TasakaFour.Column.Curvature.FloorAt.third
#print axioms TasakaFour.Column.Curvature.FloorAt.last
#print axioms TasakaFour.Column.Curvature.FloorAt.reflect
#print axioms TasakaFour.Column.Curvature.FloorAt.lead

end
end TasakaFour.Column.Curvature
