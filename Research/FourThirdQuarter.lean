import FourThirdRead

/-! # Two uses of the first quarter of an even period polynomial -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {A B C D k m r : ℕ}

namespace HighThird

def Link (q : Rows n) (C : ℕ) : Prop :=
  ∀ x y a, values q x y C (a+1) = bin (a+1) a * values q x y a (C+1)

variable (h : HighThird q C) (u : Link q C)
variable (bs : LowSecond q C)
include h u bs

theorem transfer (k i j : ℕ) :
    lowerSum (before q (C-1) (k+1)) (i+1) j =
      -bin (i+1) i * (bin (k+1) k * values q j i k (C+1)) := by
  rw [h.before_row bs,u]

theorem active {x y : ℕ} (ne : values q x y k (C+1) ≠ 0) :
    ∃ i j, i+j=x+y+1 ∧ before q (C-1) (k+1) i j ≠ 0 := by
  by_contra! z
  have a := h.transfer u bs k y x
  have b : lowerSum (before q (C-1) (k+1)) (y+1) x = 0 := by
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rw [z _ _ (by omega),mul_zero]
  rw [b] at a
  exact mul_ne_zero (neg_ne_zero.mpr (adjacent_ne y))
    (mul_ne_zero (adjacent_ne k) ne) a.symm

theorem quarter {x y : ℕ} (ne : values q x y k (C+1) ≠ 0) :
    ∃ i j, 3*i ≤ j ∧ values q j i k (C+1) ≠ 0 := by
  classical
  let g := before q (C-1) (k+1)
  let v := x+y+1
  have a : ∃ i, ∃ j, i+j=v ∧ g i j ≠ 0 := h.active u bs ne
  obtain ⟨b,c,t,d,nc⟩ := quarter_detect (before_skew q (C-1) (k+1))
    (h.before_scaled bs _) (h.active u bs ne)
  have b0 : Nat.find a ≤ b := Nat.find_min' a ⟨c,t,nc⟩
  obtain ⟨r,sm,nz⟩ := Nat.find_spec a
  have e : 4*Nat.find a < v := by dsimp [v]; omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r≠0 by omega)
  let i := Nat.find a
  refine ⟨i,j,by unfold i; omega,?_⟩
  intro z
  have p := h.transfer u bs k i j
  rw [z,mul_zero,mul_zero,lowerSum,sum_range_succ] at p
  have m : (∑ w ∈ range i, bin (i+1) w * g w (i+1+j-w)) = 0 := by
    apply sum_eq_zero
    intro w hw
    have lt := mem_range.mp hw
    have z : g w (i+1+j-w) = 0 := by
      by_contra bad
      exact Nat.find_min a lt ⟨_,by dsimp [i] at *; omega,bad⟩
    rw [z,mul_zero]
  change (∑ w ∈ range i, bin (i+1) w * g w (i+1+j-w)) +
    bin (i+1) i * g i (i+1+j-i) = 0 at p
  rw [m,zero_add,show i+1+j-i=j+1 by omega] at p
  exact mul_ne_zero (adjacent_ne i) nz p

theorem highest (live : ∃ i j k, values q i j k (C+1) ≠ 0) :
    ∃ x y k, values q x y k (C+1) ≠ 0 ∧ k+3 ≤ C ∧ 9*(x+y+1) ≤ 4*k+9 := by
  classical
  let v := (Finset.range (n+1)).filter fun k => ∃ x y, values q x y k (C+1) ≠ 0
  have sm (a b c : ℕ) (z : values q a b c (C+1) ≠ 0) : a+b+c+(C+1)=n :=
    ((unbounded_box q) _ _ _ _ z).1
  have mem (a b c : ℕ) (z : values q a b c (C+1) ≠ 0) : c ∈ v :=
    mem_filter.mpr ⟨mem_range.mpr (by have := sm a b c z; omega),a,b,z⟩
  have non : v.Nonempty := by
    obtain ⟨x,y,k,z⟩ := live
    exact ⟨k,mem x y k z⟩
  let k := v.max' non
  obtain ⟨x,y,z⟩ := (mem_filter.mp (max'_mem v non)).2
  have rev (a b c : ℕ) (e : values q a b c (C+1) ≠ 0) :
      values q c a b (C+1) ≠ 0 := by
    rwa [h.bound.symm h.sym _ c a b (by omega),h.upper a c b]
  have km : k+3 ≤ C := by
    by_contra bad
    exact z (h.upper_short _ _ _ (by omega))
  obtain ⟨a,b,ab,t⟩ := h.quarter u bs z
  obtain ⟨i,j,ij,w⟩ := h.quarter u bs (rev _ _ _ t)
  have jk : j ≤ k := le_max' v _ (mem _ _ _ (rev _ _ _ (rev _ _ _ w)))
  have := sm _ _ _ z
  have := sm _ _ _ t
  have := sm _ _ _ w
  refine ⟨x,y,k,z,km,?_⟩
  dsimp [k] at *
  omega

end HighThird

#print axioms TasakaFour.Column.Curvature.HighThird.quarter
#print axioms TasakaFour.Column.Curvature.HighThird.highest
end
end TasakaFour.Column.Curvature
