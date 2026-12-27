import FourJetComplete
import FourJetFreeColumn
import FourJetHomogeneous

/-! A free origin under all sixteen equations, and exact recovery of the mixed coefficient A(1,2) when the origin is specified. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

namespace Layer
variable {k n a b i : ℕ}

namespace Jet

variable {A : Coeff}

theorem pass_origin (v : Pass n A) :
    diagonal n * A 0 0 + obstruction n A = 0 := by
  rw [← collapse,obstruction,← sum_add_distrib]
  apply sum_eq_zero
  intro l b
  have e := v l (mem_range.mp b)
  rw [split_reading _ _ _ (mem_range.mp b)] at e
  rw [← mul_add,add_comm,e,mul_zero]

def clear12 (A : Coeff) : Coeff :=
  fun i j => if i=1 ∧ j=2 then 0 else A i j

theorem recover12 (v : Pass n A) :
    A 1 2 = -(diagonal n * A 0 0 + obstruction n (clear12 A)) / factor n := by
  have e := pass_origin v
  have t : amend (clear12 A) (A 1 2) = A := by
    funext i j
    by_cases w : i=1 ∧ j=2
    · obtain ⟨rfl,rfl⟩ := w
      simp [clear12,amend]
    simp [amend,clear12,w]
  have a := amend_obs n (clear12 A) (A 1 2)
  rw [t] at a
  rw [a] at e
  apply (eq_div_iff (factor_ne n)).mpr
  linear_combination e

theorem free_origin (n : ℕ) (A : Coeff) (c : ℂ) :
    ∃ B, Pass n B ∧ B 0 0 = c ∧
      ∀ i j, ¬ Pick i j → (i ≠ 1 ∨ j ≠ 2) → B i j = A i j := by
  let z := -(diagonal n*c + obstruction n A) / factor n
  obtain ⟨x,v,_⟩ := complete n (amend A z)
  refine ⟨_,v,?_,?_⟩
  · have b := pass_origin v
    have u : obstruction n (fill (amend A z) x) = obstruction n (amend A z) := by
      simp only [obstruction,fill_rest]
    rw [u,amend_obs] at b
    have h : z * factor n = -(diagonal n*c + obstruction n A) := div_mul_cancel₀ _ (factor_ne n)
    apply mul_left_cancel₀ (first n).1
    linear_combination b - h
  intro i j l e
  unfold Pick at l
  rw [fill,ite_eq_right l,amend,ite_eq_right (by tauto),add_zero]

theorem pass_unequal (v : Pass n A) (u : A 0 0 = 1) :
    entry (series (n+9) A) 0 1 ≠ entry (series (n+9) A) 1 0 := by
  intro t
  have d := row_zero_relation (v 0 (by decide))
  rw [t,sub_self,mul_zero,u,mul_one] at d
  exact (show (0:ℂ) ≠ 4*((n+9:ℕ):ℂ)^2+7*((n+9:ℕ):ℂ)+24 by
    exact_mod_cast (show 0 ≠ 4*(n+9)^2+7*(n+9)+24 by omega)) d

theorem free12 (n : ℕ) :
    ∃ A, Pass n A ∧ A 0 0 = 1 ∧ A 1 2 ≠ 0 ∧
      ∀ i j, ¬ Pick i j → (i ≠ 1 ∨ j ≠ 2) → A i j = 0 := by
  obtain ⟨A,v,e,u⟩ := free_origin n (fun _ _ => 0) 1
  refine ⟨A,v,e,?_,u⟩
  intro z
  have b : Small (n+9) A := by
    intro i j _ w
    unfold Omit at w
    by_cases h : i=1 ∧ j=2
    · obtain ⟨rfl,rfl⟩ := h
      exact z
    exact u i j (by unfold Pick; omega) (by omega)
  have c := pass_origin v
  have f : obstruction n A = 0 := by simp [obstruction,rem_zero b]
  rw [e,mul_one,f,add_zero] at c
  exact (first n).1 c

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pass_origin
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.recover12
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.free_origin
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pass_unequal
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.free12
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
