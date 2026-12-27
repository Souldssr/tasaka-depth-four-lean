import FourEarlyRows
import FourPascalWindow

/-! # Two disjoint ranges of indices on one slice -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
open Pascal
variable {h k p : ℕ}

namespace Small
variable (g : Small n h G)
include g

theorem subblock (hk : k ≤ h) (u : l ≤ h) (hn : 5*h+2+2*l ≤ n)
    (b : ∀ i ≤ h, ∀ j ≤ h, l < j → entry n G i j k = 0) :
    ∀ i ≤ h, ∀ j ≤ h, entry n G i j k = 0 := by
  intro i hi j hj
  have a (a : ℕ) (ha : a ≤ l) : row1 n h G a j k = 0 := by
    refine short_rows (w:=fun r => row1 n h G a r k) u ?_ ?_ j hj
    · intro r hr v
      unfold row1 evenRow series
      apply sum_eq_zero
      intro x hx
      dsimp only
      rw [b x (by have := mem_range.mp hx; omega) r hr v,mul_zero]
    exact fun d hd => g.early a d k (by omega) hk
  refine short_rows (w:=fun x => entry n G x j k) u ?_ a i hi
  intro x hx v
  rw [entry,g.left,show n-x-j-k=n-j-x-k by omega]
  exact b j hj x hx v

theorem separated (hk : k ≤ h) (u : l ≤ h) (v : p ≤ h)
    (hn : 5*h+2+2*l ≤ n) (hgap : 7*h+2 ≤ n+p)
    (z : ∀ i < p, ∀ j ≤ h, l < j → entry n G i j k = 0) :
    ∀ i ≤ h, ∀ j ≤ h, entry n G i j k = 0 := by
  apply g.subblock hk u hn
  intro i hi j hj e
  refine window (m:=h-p) (p:=p) (w:=fun x => entry n G x j k)
    (by omega) ?_ ?_ i hi
  · intro x hx t
    exact z x (by omega) j hj e
  intro a ha
  change row1 n h G a j k = 0
  refine evenRow_zero (w:=fun r => row1 n h G a r k) ?_ j hj
  exact fun d hd => g.early a d k (by omega) hk

theorem external (i j k x : ℕ) (v : G x i j k ≠ 0) :
    x+i+j+k=n ∧ i ≤ h ∧ j ≤ h ∧ k ≤ h := by
  refine ⟨g.wt _ _ _ _ v,?_,?_,?_⟩
  · exact le_of_not_gt fun t => v (by rw [g.left,g.right _ j i k,g.bound _ _ _ _ t])
  · exact le_of_not_gt fun t => v (by rw [g.right,g.bound _ _ _ _ t])
  exact le_of_not_gt fun t => v (g.bound _ _ _ _ t)

theorem lone (hn : 4*h < n) (i j k x : ℕ) (v : G x i j k ≠ 0) :
    delta G i x j k ≠ 0 := by
  have := g.external i j k x v
  have z : G i x j k = 0 := not_not.mp fun t => by
    have := g.external x j k i t
    omega
  rw [delta,z,zero_sub]
  exact neg_ne_zero.mpr v

end Small
#print axioms TasakaFour.Column.Curvature.Small.subblock
#print axioms TasakaFour.Column.Curvature.Small.separated
end
end TasakaFour.Column.Curvature
