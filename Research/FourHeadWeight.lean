import FourBoundaryCurve

/-!
# Weighted reflection on a binary kernel row

In a head slice, if the first letter of the remaining triple were
larger than the second peak, the binary row at that letter would have
a weighted reflection. At each first possible entry the reflection
and the binary equation give incompatible factors.
-/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {m r : ℕ}

theorem two_weighted {g : Slice} (e : ∀ i j, two g i j = 0)
    (h : ∀ i j, bin (i+1) i * g i (j+1) = bin (j+1) j * g j (i+1)) :
    ∀ i j, g i j = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro j
    cases j with
    | zero => exact two_second_low e (l:=0) (by intro a _ u; omega) 0 i le_rfl
    | succ j =>
      have v := two_lead e (l:=i) (fun a b ha => ih a ha b) j
      have u := h i j
      rw [v,← mul_assoc, mul_comm (bin (j+1) j),mul_assoc] at u
      have w := mul_left_cancel₀ (adjacent_ne i) u
      have ne : bin (j+1) j - 1 ≠ 0 := (sub_pos.mpr (bin_next_gt j)).ne'
      exact (mul_eq_zero.mp (show (bin (j+1) j - 1)*g i (j+1)=0 by
        linear_combination -w)).resolve_left ne

theorem Split.edge (p : Split P) (u : capped (r+1) P) (i j : ℕ) :
    bin (i+1) i * P i (r+1) (j+1) = bin (j+1) j * P j (r+1) (i+1) := by
  have v (a b : ℕ) : lowerSum (level P b) (a+1) r = bin (a+1) a * P a (r+1) b := by
    rw [lowerSum,sum_range_succ,show a+1+r-a=r+1 by omega,level]
    have z : ∑ t ∈ range a, bin (a+1) t * level P b t (a+1+r-t) = 0 := by
      apply sum_eq_zero
      intro t ht
      have := mem_range.mp ht
      rw [level,u _ _ _ (by omega),mul_zero]
    rw [z,zero_add]
  rw [← v,← v]
  exact p.commute _ _ _

namespace Head
variable (p : Head f m)
include p

theorem binary_row (u : capped r (lead f m)) (j k : ℕ) :
    f m r j k = f r m j k := by
  have v := p.identity k r j
  have z : lowerSum (fun i t => lead f m i t j) k r = 0 := by
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    dsimp only
    rw [u _ _ _ (by omega),mul_zero]
  exact sub_eq_zero.mp (v.trans z)

theorem remove_row (u : capped (r+1) (lead f m))
    (z : ∀ i k, f m i (r+1) k = 0) (j k : ℕ) :
    f m (r+1) j k = 0 ∧ f (r+1) m j k = 0 := by
  have h (i t : ℕ) : lead f m i (r+1) t = -f (r+1) m i t := by
    rw [lead,z,p.binary_row u,zero_sub]
  have t : f (r+1) m j k = 0 := by
    apply two_weighted (p.lines (r+1)) _ j k
    intro a b
    simpa only [h,mul_neg,neg_inj] using p.split.edge u a b
  exact ⟨(p.binary_row u j k).trans t,t⟩

theorem first_bound (b : Box n s f) (z : ∀ i j k, r < j → f m i j k = 0) :
    ∀ i j k, r < i → f m i j k = 0 ∧ f i m j k = 0 := by
  have h (l : ℕ) : ∀ i j k, s < i+l → r < i → f m i j k = 0 ∧ f i m j k = 0 := by
    induction l with
    | zero =>
      intro i j k hi _
      exact ⟨not_not.mp (fun t => by have := b _ _ _ _ t; omega),
        not_not.mp (fun t => by have := b _ _ _ _ t; omega)⟩
    | succ l ih =>
      intro i j k hi ri
      cases i with
      | zero => omega
      | succ i =>
        have v (a d c : ℕ) (u : i+1 < a ∨ i+1 < d) : f m a d c = 0 := by
          rcases u with u|u
          · exact (ih _ _ _ (by omega) (by omega)).1
          exact z _ _ _ (by omega)
        apply p.remove_row _ (fun a d => z a _ d ri)
        intro a d c u
        rw [lead,v _ _ _ u,v _ _ _ u.symm,sub_self]
  exact fun i j k hi => h (s+1) i j k (by omega) hi

end Head

#print axioms TasakaFour.Column.Curvature.two_weighted
#print axioms TasakaFour.Column.Curvature.Split.edge
#print axioms TasakaFour.Column.Curvature.Head.first_bound
end
end TasakaFour.Column.Curvature
