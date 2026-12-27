import FourJointEliminate

/-! A necessary sign change for complex coefficients in every degree.
The relation has strictly positive weights, even on modes supported on
just one of the invariants. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

namespace Network
variable {s k m : ℕ} {r : Fin s → Mode} {a : Fin s → ℂ}

def charge (m : ℕ) (v : Mode) : ℝ :=
  3*(51^m * 9^v.t * 21^v.u * 400^v.v) + 39^m * 1^v.t * 19^v.u * 900^v.v

theorem charge_pos (m : ℕ) (v : Mode) : 0 < charge m v := by
  unfold charge
  positivity

theorem charge_eval (m : ℕ) (v : Mode) :
    (charge m v : ℂ) = 3*wave m v (3:ℂ) 4 (-1) + wave m v (1:ℂ) 3 (-2) := by
  norm_num [charge,wave]

theorem weighted_zero (p : Grade k (expansion m r a)) (h : Residue (expansion m r a)) :
    ∑ i, charge m (r i) • a i = 0 := by
  have j := reverse p h
  simp only [expansion,mul_sum,← sum_add_distrib] at j
  simpa only [Complex.real_smul,charge_eval,add_mul,mul_assoc] using j

theorem sign_change (p : Grade k (expansion m r a)) (h : Residue (expansion m r a))
    (L : ℂ →ₗ[ℝ] ℝ) (i : Fin s) (pos : 0 < L (a i)) :
    ∃ j, L (a j) < 0 := by
  have u := congrArg L (weighted_zero p h)
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at u
  by_contra! e
  have t : 0 < ∑ j, charge m (r j) * L (a j) := sum_pos'
    (fun j _ => mul_nonneg (charge_pos _ _).le (e j))
    ⟨i,mem_univ _,mul_pos (charge_pos _ _) pos⟩
  exact t.ne' u

theorem cone_zero (p : Grade k (expansion m r a)) (h : Residue (expansion m r a))
    (L : ℂ →ₗ[ℝ] ℝ) (pos : ∀ i, a i ≠ 0 → 0 < L (a i)) : a = 0 := by
  funext i
  by_contra z
  obtain ⟨j,e⟩ := sign_change p h L i (pos i z)
  by_cases v : a j = 0
  · rw [v,map_zero] at e
    exact lt_irrefl _ e
  exact (pos j v).not_ge e.le

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Network.weighted_zero
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Network.sign_change
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Network.cone_zero
end Network
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
