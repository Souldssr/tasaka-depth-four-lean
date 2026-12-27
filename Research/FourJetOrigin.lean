import FourJetSplit
import FourJetInvert

/-! The first pivot recovers the origin from at most twenty genuinely
mixed coefficients. The functional itself uses neither c00 nor the first layer. -/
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

def obstruction (n : ℕ) (A : Coeff) : ℂ :=
  ∑ l ∈ range 16, horner (comb0 l) (n:ℂ) * reading n l (rest A)

theorem collapse (A : Coeff) (n : ℕ) :
    (∑ l ∈ range 16, horner (comb0 l) (n:ℂ) *
      ∑ s ∈ range 16, horner (matrix l s) (n:ℂ) * select A s) =
      diagonal n * A 0 0 := by
  have u (j : ℕ) :
      (∑ l ∈ range 16, horner (comb0 l) (n:ℂ) *
        (horner (matrix l j) (n:ℂ) * select A j)) =
      horner (dot comb0 (fun l => matrix l j) 16) (n:ℂ) * select A j := by
    rw [dot_eval,sum_mul]
    simp only [mul_assoc]
  simp only [mul_sum]
  rw [sum_comm,sum_eq_single_of_mem 0 (mem_range.mpr (by decide)),u]
  · rfl
  intro j l ne
  rw [u,(first n).2 j (mem_range.mp l) ne,zero_mul]

theorem constant_read (A : Coeff) (k : ℕ) : entry (series k A) 0 0 = A 0 0 :=
  layer_read (m:=0) (fun _ _ a => by omega) rfl (by omega)

theorem recovery (h : Residue (series (n+9) A)) :
    diagonal n * entry (series (n+9) A) 0 0 + obstruction n A = 0 := by
  rw [constant_read,← collapse,obstruction,← sum_add_distrib]
  apply sum_eq_zero
  intro l b
  have e := zero_reading h l
  rw [split_reading _ _ _ (mem_range.mp b)] at e
  rw [← mul_add,add_comm,e,mul_zero]

theorem independent (p : Grade (n+9) (series (n+9) A)) (h : Residue (series (n+9) A)) :
    entry (series (n+9) A) 0 1 = entry (series (n+9) A) 1 0 ↔ obstruction n A = 0 := by
  rw [← constant_iff p h (by omega)]
  have e := recovery h
  constructor
  · intro v; rwa [v,mul_zero,zero_add] at e
  intro v
  rw [v,add_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (first n).1

theorem mixed_identity (p : Grade (n+9) (series (n+9) A)) (h : Residue (series (n+9) A)) :
    6 * diagonal n * (entry (series (n+9) A) 0 1 - entry (series (n+9) A) 1 0) +
      (4*((n+9:ℕ):ℂ)^2 + 7*((n+9:ℕ):ℂ)+24) * obstruction n A = 0 := by
  linear_combination diagonal n * first_relation p h (by omega) +
    (4*((n+9:ℕ):ℂ)^2 + 7*((n+9:ℕ):ℂ)+24) * recovery h

def Small (k : ℕ) (A : Coeff) : Prop :=
  ∀ i j, i+3*j ≤ k → Omit i j → A i j = 0

theorem rem_zero (v : Small (n+9) A) (l : ℕ) : reading n l (rest A) = 0 := by
  apply sum_eq_zero
  intro i a
  apply sum_eq_zero
  intro j b
  rw [mem_range] at a b
  unfold rest
  split
  · rename_i e
    rw [v i j (by omega) e,mul_zero]
  rw [mul_zero]

theorem eight_layers (h : Residue (series (n+9) A)) (v : Small (n+9) A) :
    Before (n+9) 8 (series (n+9) A) := by
  have s : Solves matrix n (select A) := by
    intro l b
    have u := zero_reading h l
    rwa [split_reading _ _ _ b,rem_zero v,zero_add] at u
  apply (before_iff _ _ _).mpr
  intro i j l b
  by_cases e : Omit i j
  · exact v i j b e
  obtain ⟨a,w,rfl,rfl⟩ := locate (show Pick i j by unfold Pick; unfold Omit at e; omega)
  exact eliminate s a w

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.collapse
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.recovery
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.independent
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.mixed_identity
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.eight_layers
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
