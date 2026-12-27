import FourJetValuation

/-! # Only the diagonal of sum three can carry a nonconstant solution -/
namespace TasakaFour.Column.Jet
noncomputable section
open Finset Curvature FaceConditions
variable {s n m r : ℕ} {f g : Slice} {a b c d : ℚ}
variable {u v : ℕ → ℚ}

theorem small_cancel (p : Initial s v c)
    (h : ∀ i j, 0 < i → 0 < j → i+j=s+1 → v i-v j = c*(4^j-4^i))
    (lo : 2 ≤ s) (hi : s ≤ 5) (ne : s ≠ 3) : c = 0 := by
  interval_cases s
  · have a := p 0 1 rfl
    have b := p 1 0 rfl
    have t := h 1 2 (by omega) (by omega) rfl
    norm_num [mult,offset,Finset.sum_range_succ,adjustedDiff,bin,Nat.choose] at a b t
    linarith
  · contradiction
  · have a := p 0 3 rfl
    have b := p 1 2 rfl
    have d := p 2 1 rfl
    have t := h 2 3 (by omega) (by omega) rfl
    norm_num [mult,offset,Finset.sum_range_succ,adjustedDiff,bin,Nat.choose] at a b d t
    linarith
  have a := p 0 4 rfl
  have b := p 1 3 rfl
  have d := p 2 2 rfl
  have e := p 3 1 rfl
  have t := h 2 4 (by omega) (by omega) rfl
  norm_num [mult,offset,Finset.sum_range_succ,adjustedDiff,bin,Nat.choose] at a b d e t
  linarith

theorem Compatible.unscaled (p : Compatible s u) (ne : s ≠ 3) : Reflection s u 0 := by
  by_cases lo : 2 ≤ s
  case neg =>
    intro i j hi hj e
    rw [show i=j by omega,sub_self,sub_self,mul_zero]
  obtain ⟨c,h⟩ := p.reflect lo
  have v := p.initial h
  have z : c = 0 := by
    by_cases sm : s ≤ 5
    · exact small_cancel v h.center lo sm ne
    by_cases hi : 8 ≤ s
    · exact h.cancel v hi
    by_contra nc
    rcases (show s=6 ∨ s=7 by omega) with w|w
    · have t := h.divides v nc 3 4 (by decide) (by decide) (by omega)
      exact (by decide : ¬ 3^(2*3) ∣ product 4 * (4^4-4^3)) t
    have t := h.divides v nc 3 5 (by decide) (by decide) (by omega)
    exact (by decide : ¬ 3^(2*3) ∣ product 5 * (4^5-4^3)) t
  rwa [z] at h

theorem Compatible.constant (p : Compatible s u) (ne : s ≠ 3) (i : ℕ) (hi : i ≤ s) :
    u i = u 0 := by
  obtain ⟨z,t⟩ := (p.initial (p.unscaled ne)).clear (r:=s) (n:=0) le_rfl (by omega) i hi
  simp only [adjusted,zero_mul,sub_zero,mul_zero,add_zero] at t
  have h : (product s : ℚ) ≠ 0 := by exact_mod_cast (product_pos s).ne'
  linarith [(mul_eq_zero.mp t).resolve_left h]

#print axioms TasakaFour.Column.Jet.Compatible.unscaled
#print axioms TasakaFour.Column.Jet.Compatible.constant
end
end TasakaFour.Column.Jet
