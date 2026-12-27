import FourPrefixPeaks
import FourTwoUpper

/-!
# Three symmetric normalized moments

For a skew Jacobi tensor, suppose the normalized lower sums are
symmetric in all three indices.  A two-term calculation at the first
possibly nonzero row determines the tensor from its axis.
-/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}

structure SymMom (P W : Triple.Form) : Prop where
  skew : ∀ i j k, P i j k = -P j i k
  jac : ∀ i j k, P i j k + P j k i + P k i j = 0
  first : ∀ i j k, W i j k = W j i k
  last : ∀ i j k, W i j k = W i k j
  read : ∀ i j k, lowerSum (level P k) (i+1) j = bin (i+1) i * W i j k

theorem above_six {i : ℕ} (v : 0 < i) : 6 < bin (i+1) i := by
  unfold bin
  rw [← Nat.choose_symm (by omega : 2*(i+1) ≤ 2*(i+1+1)),show 2*(i+1+1)-2*(i+1)=2 by omega]
  exact_mod_cast (show 6 < Nat.choose (2*(i+1+1)) 2 from
    lt_of_lt_of_le (by decide : 6 < Nat.choose 6 2) (Nat.choose_le_choose 2 (by omega)))

theorem unequal_bins {i : ℕ} (v : 0 < i) : bin (i+2) i ≠ bin (i+2) (i+1) := by
  intro h
  have g := adjacent_step i
  rw [h,mul_comm] at g
  exact (above_six v).ne (mul_left_cancel₀ (adjacent_ne _) g)

namespace SymMom
variable (p : SymMom P W)
include p

theorem rev (i j k : ℕ) : W i j k = W k j i := by
  rw [p.first,p.last,p.first]

theorem floor (z : ∀ i j k, i < l → P i j k = 0) (j k : ℕ) :
    P l (j+1) k = W l j k := by
  have e := p.read l j k
  rw [lowerSum,sum_range_succ] at e
  have h : (∑ i ∈ range l, bin (l+1) i * level P k i (l+1+j-i)) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [level,z _ _ _ (mem_range.mp hi),mul_zero]
  rw [h,zero_add,level,show l+1+j-l=j+1 by omega] at e
  exact mul_left_cancel₀ (adjacent_ne _) e

theorem floor_zero (z : ∀ i j k, i < l → P i j k = 0) (k : ℕ) : P l 0 k = 0 := by
  cases l with
  | zero => exact neg_eq_self.mp (p.skew 0 0 k).symm
  | succ l => rw [p.skew,z _ _ _ (by omega),neg_zero]

theorem step (z : ∀ i j k, i < l → P i j k = 0)
    (i : ℕ) (hi : 0 < i) (ih : ∀ u, u < i → ∀ v, W l u v = 0)
    (j : ℕ) : W l i (j+1) = 0 := by
  have e := p.read (i+1) j l
  rw [lowerSum,sum_range_succ,sum_range_succ,p.rev,p.last l j] at e
  have sm : (∑ r ∈ range i, bin (i+2) r * level P l r (i+2+j-r)) = 0 := by
    apply sum_eq_zero
    intro r hr
    have t := mem_range.mp hr
    obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i+2+j-r ≠ 0)
    have u : P l r (v+1) = 0 := by
      cases r with
      | zero => exact p.floor_zero z _
      | succ r => rw [p.floor z,ih r (by omega)]
    have a := p.jac l r (v+1)
    rw [u,p.skew (v+1) l,p.floor z,p.last l v,ih r t] at a
    rw [level,hv,show P r (v+1) l = 0 by linarith,mul_zero]
  have a := p.jac l (i+1) (j+1)
  rw [p.floor z,p.skew (j+1) l,p.floor z,p.last l j] at a
  have b : P i (j+2) l = W l i (j+1) := by
    have y := p.jac l i (j+2)
    have x : P l i (j+2) = 0 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      rw [p.floor z,ih k (by omega)]
    rw [x,p.skew (j+2) l,p.floor z,p.last l (j+1)] at y
    linear_combination y
  rw [sm,zero_add,level,level,show i+2+j-i=j+2 by omega,
    show i+2+j-(i+1)=j+1 by omega,b] at e
  apply (mul_eq_zero.mp (show (bin (i+2) i - bin (i+2) (i+1)) * W l i (j+1) = 0 by
    linear_combination e - bin (i+2) (i+1) * a)).resolve_left (sub_ne_zero.mpr (unequal_bins hi))

end SymMom

#print axioms TasakaFour.Column.Curvature.SymMom.step
end
end TasakaFour.Column.Curvature
