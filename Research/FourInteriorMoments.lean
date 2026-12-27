import FourSplitGaps
import FourHeadInterior

/-! # Vanishing moments forced by the lower support of a Jacobi tensor -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {A B C D m d r k : ℕ}
namespace Hollow
variable (p : Hollow s P)
include p

theorem low_moments (z : ∀ i j k, i<m → P i j k = 0)
    (x y k : ℕ) (hx : x<m) : lowerSum (level P (k+1)) y x = 0 := by
  induction x using Nat.strong_induction_on generalizing k with
  | h x ih =>
    have w : (∑ i ∈ range (x+1),
        bin (x+1) i * lowerSum (level P (k+i+1)) y (x-i)) = 0 := by
      rw [← p.curve (x+1) y k]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [lowerSum,mul_sum]
      apply sum_congr rfl
      intro j hj
      have := mem_range.mp hj
      rw [rotateThree,z i _ _ (by omega),p.swap _ i,z i _ _ (by omega),
        neg_zero,zero_add,add_zero,level,
        show x+1+y-i-j-1=y+(x-i)-j by omega,mul_assoc]
    rw [sum_eq_single 0] at w
    · have b : bin (x+1) 0 = bin (x+1) x := by
        simpa using (bin_rev (x+1) 0 (by omega)).symm
      rw [b,Nat.add_zero,Nat.sub_zero] at w
      exact (mul_eq_zero.mp w).resolve_left (adjacent_ne x)
    · intro i hi ne
      have := mem_range.mp hi
      rw [ih (x-i) (by omega) _ (by omega),mul_zero]
    simp

theorem width (z : ∀ i j k, i<m → P i j k = 0)
    (i j k : ℕ) (ne : P i j k ≠ 0) : 4*m < i+j := by
  cases k with
  | zero => exact (ne (p.axes _ _ _ (Or.inr (Or.inr rfl)))).elim
  | succ k =>
    have e := gaps (g:=level P (k+1)) (r:=i+j) (l:=m) (d:=m)
      (fun _ _ => p.swap _ _ _) (fun _ _ _ h => z _ _ _ h)
      (fun a b _ h => ⟨by rw [level,p.swap,z b _ _ h,neg_zero],p.low_moments z b a k h⟩)
      ⟨i,j,rfl,ne⟩
    omega

theorem upper_width (z : ∀ i j k, i<m → P i j k = 0)
    (cap : ∀ i j k, A < i → P i j k = 0)
    (i j k : ℕ) (ne : P i j k ≠ 0) : i+j+2*m<2*A := by
  cases k with
  | zero => exact (ne (p.axes _ _ _ (Or.inr (Or.inr rfl)))).elim
  | succ k =>
    have e := gaps (g:=level P (k+1)) (r:=i+j) (l:=i+j-A) (d:=m)
      (fun _ _ => p.swap _ _ _)
      (fun a b _ _ => by rw [level,p.swap,cap b _ _ (by omega),neg_zero])
      (fun a b _ h => ⟨by rw [level,p.swap,z b _ _ h,neg_zero],p.low_moments z b a k h⟩)
      ⟨i,j,rfl,ne⟩
    omega

theorem five (i j k : ℕ) (ne : P i j k ≠ 0) : k+5≤s ∧ 6≤s := by
  have := p.width (m:=1) (fun _ _ _ _ => p.axes _ _ _ (by omega)) i j k ne
  have := p.wt _ _ _ ne
  have hk : k ≠ 0 := fun h => ne (p.axes _ _ _ (Or.inr (Or.inr h)))
  omega

end Hollow
#print axioms TasakaFour.Column.Curvature.Hollow.low_moments
#print axioms TasakaFour.Column.Curvature.Hollow.upper_width
#print axioms TasakaFour.Column.Curvature.Hollow.five
end
end TasakaFour.Column.Curvature
