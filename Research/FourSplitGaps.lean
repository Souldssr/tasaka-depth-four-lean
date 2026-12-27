import FourNodeRow

/-! # Simultaneous left and right gaps in the weighted moments -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {C D d r a k : ℕ} {g : Slice}

theorem gaps (sk : ∀ i j, g i j = -g j i)
    (low : ∀ i j, i+j=r → i < l → g i j = 0)
    (far : ∀ i j, i+j=r → j < d → g i j = 0 ∧ lowerSum g i j = 0)
    (ne : ∃ i j, i+j=r ∧ g i j ≠ 0) : 2*l+2*d < r := by
  obtain ⟨a,b,t,w⟩ := ne
  have ab : a ≠ b := by rintro rfl; exact w (neg_eq_self.mp (sk a a).symm)
  have u : l ≤ a := le_of_not_gt fun h => w (low _ _ t h)
  have v : l ≤ b := le_of_not_gt fun h => w (by
    rw [sk,low b a (by omega) h,neg_zero])
  have y : d ≤ b := le_of_not_gt fun h => w (far a b t h).1
  by_contra! bad
  have bnd : Band (halves g) r l (d-1) := by
    intro i j e h nz
    have ge : l ≤ i := by
      by_contra! z
      exact nz (sub_eq_zero.mp ((halves_eq sk i j).trans (low _ _ e z)))
    omega
  have eq : ∀ i j, i+j=r → halves g i j = halves g j i := by
    apply bnd.initial
    intro k hk
    obtain ⟨e,z⟩ := far (r-k) k (by omega) (by omega)
    have j := jump_flip (r-k) k (halves g)
    have f : g k (r-k) = 0 := by rw [sk,e,neg_zero]
    rw [halves_jump sk,z,show r-k+k=r by omega] at j
    simpa only [halves,e,f,zero_div,zero_add,neg_zero] using j
  exact w ((halves_eq sk a b).symm.trans (sub_eq_zero.mpr (eq a b t)))

namespace Split
variable (p : Split P)
include p

theorem before (z : ∀ i j k, k ≤ d → P i j k = 0)
    (i j k : ℕ) (hi : i < d) : P i j k = 0 := by
  have v (a b : ℕ) (t : a ≤ d) :
      jump a b (halves (level P k)) = 0 := by
    rw [halves_jump (f:=level P k) (fun i j => p.skew i j k)]
    unfold level
    rw [p.commute]
    simp [lowerSum,z _ _ _ t]
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    cases j with
    | zero =>
      rcases i.eq_zero_or_pos with rfl|u
      · exact neg_eq_self.mp (p.skew _ _ _).symm
      rw [p.skew,ih 0 u _ (by omega),neg_zero]
    | succ j =>
      have t := v (i+1) j (by omega)
      rw [halves_jump (f:=level P k) (fun i j => p.skew i j k),neg_eq_zero,
        lowerSum,sum_range_succ] at t
      have e : (∑ x ∈ range i, bin (i+1) x * level P k x (i+1+j-x)) = 0 := by
        apply sum_eq_zero
        intro x hx
        have := mem_range.mp hx
        rw [level,ih x this _ (by omega),mul_zero]
      rw [e,zero_add,show i+1+j-i=j+1 by omega] at t
      exact (mul_eq_zero.mp t).resolve_left (adjacent_ne i)

end Split
#print axioms TasakaFour.Column.Curvature.gaps
#print axioms TasakaFour.Column.Curvature.Split.before
end
end TasakaFour.Column.Curvature
