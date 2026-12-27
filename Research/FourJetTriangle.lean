import FourJetAlgebra

/-! A lower triangular system after multiplying the rows by integer
polynomials. Each pivot has nonnegative coefficients and positive constant term. -/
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

def weight (i : ℕ) : ℕ :=
  if i=0 then 0 else if i=2 then 1 else if i=4 then 2 else if i=15 then 3 else i+4

def check (M : Table) (B : Vec) (i : ℕ) : Bool :=
  every (fun j => if j=i then pos (dot B (fun l => M l j) 16) else
    if weight j < weight i then true else zero (dot B (fun l => M l j) 16)) 16

def Solves (M : Table) (n : ℕ) (x : ℕ → ℂ) : Prop :=
  ∀ l < 16, ∑ j ∈ range 16, horner (M l j) (n:ℂ) * x j = 0

theorem pivot {M : Table} {B : Vec} {x : ℕ → ℂ} (c : check M B i = true)
    (h : Solves M n x) (a : i < 16) (v : ∀ j < 16, weight j < weight i → x j = 0) :
    x i = 0 := by
  have e : (∑ j ∈ range 16, horner (dot B (fun l => M l j) 16) (n:ℂ)*x j) = 0 := by
    simp only [dot_eval,sum_mul,mul_assoc]
    rw [sum_comm]
    apply sum_eq_zero
    intro l z
    rw [← mul_sum,h l (mem_range.mp z),mul_zero]
  unfold check at c
  rw [sum_eq_single_of_mem i (mem_range.mpr a)] at e
  · have t := get_every c a
    rw [ite_eq_left rfl] at t
    exact (mul_eq_zero.mp e).resolve_left (positive t n)
  intro j j' ne
  have t := get_every c (mem_range.mp j')
  rw [ite_eq_right ne] at t
  split at t
  · rename_i w
    rw [v _ (mem_range.mp j') w,mul_zero]
  rw [vanishes _ t,zero_mul]

theorem injective {M : Table} {x : ℕ → ℂ} (c : ∀ i < 16, ∃ B, check M B i = true)
    (h : Solves M n x) : ∀ i < 16, x i = 0 := by
  have p (q : ℕ) : ∀ i < 16, weight i = q → x i = 0 := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro i l e
      obtain ⟨B,s⟩ := c i l
      exact pivot s h l (fun j a b => ih (weight j) (by omega) j a rfl)
  exact fun i l => p _ i l rfl

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.pivot
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.injective
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
