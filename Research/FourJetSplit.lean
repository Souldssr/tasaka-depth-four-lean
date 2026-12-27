import FourJetSignal

/-! Separate the sixteen selected coefficients from the terms divisible
by V squared which can still enter these readings. -/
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

def Pick (i j : ℕ) : Prop := i+j < 8 ∧ (j ≤ 1 ∨ (i=0 ∧ j=2))
def Omit (i j : ℕ) : Prop := i+j < 8 ∧ 2 ≤ j ∧ (i ≠ 0 ∨ j ≠ 2)
instance (i j : ℕ) : Decidable (Omit i j) := by unfold Omit; infer_instance

def rest (A : Coeff) : Coeff := fun i j => if Omit i j then A i j else 0
def select (A : Coeff) (s : ℕ) := A (mi s) (vj s)

theorem pick_of (a : i < 16) : Pick (mi i) (vj i) := by
  unfold Pick mi vj
  split_ifs <;> omega

theorem locate (b : Pick i j) : ∃ a < 16, mi a = i ∧ vj a = j := by
  unfold Pick at b
  by_cases c : j=2
  · exact ⟨15,by decide,show 0 = i by omega,show 2 = j by omega⟩
  have hi : i ≤ 7 := by omega
  have hj : j ≤ 1 := by omega
  refine ⟨if j=0 then 2*i-1 else 2*i+2,by split_ifs <;> omega,?_⟩
  interval_cases i <;> interval_cases j <;> decide

theorem distinct (a : i < 16) (b : j < 16) (u : mi i = mi j) (v : vj i = vj j) : i=j := by
  unfold mi at u
  unfold vj at v
  split_ifs at u v <;> omega

theorem mode_matrix (n l s : ℕ) (b : l < 16) (c : s < 16) :
    readMode n l (mi s) (vj s) = horner (matrix l s) (n:ℂ) := by
  have t := (size s c).1
  have e : modes (n+9) (mi s) (vj s) = mode (mi s) (vj s) n := by
    simp only [mode,modes,show n+9-(mi s+3*vj s)=9-(mi s+3*vj s)+n by omega]
  rw [readMode,e]
  exact interpret l s b c n

theorem split_term (A : Coeff) (a : i+3*j ≤ n+9) (l : ℕ) :
    readMode n l i j * A i j =
      readMode n l i j * rest A i j +
      ∑ s ∈ range 16, if i=mi s ∧ j=vj s then readMode n l i j * A i j else 0 := by
  by_cases p : Pick i j
  · obtain ⟨s,b,u,v⟩ := locate p
    have e : ¬ Omit i j := by unfold Pick at p; unfold Omit; omega
    rw [rest,ite_eq_right e,mul_zero,zero_add,sum_eq_single_of_mem s (mem_range.mpr b),
      ite_eq_left ⟨u.symm,v.symm⟩]
    intro t c d
    exact ite_eq_right (fun w => d (distinct (mem_range.mp c) b
      (w.1.symm.trans u.symm) (w.2.symm.trans v.symm)))
  have z (s : ℕ) (h : s ∈ range 16) :
      (if i=mi s ∧ j=vj s then readMode n l i j * A i j else 0) = 0 := by
    refine ite_eq_right ?_
    rintro ⟨rfl,rfl⟩
    exact p (pick_of (mem_range.mp h))
  rw [sum_eq_zero z,add_zero]
  by_cases e : Omit i j
  · rw [rest,ite_eq_left e]
  rw [vanishing a (by unfold Omit at e; unfold Pick at p; omega),zero_mul,zero_mul]

theorem split_reading (A : Coeff) (n l : ℕ) (b : l < 16) :
    reading n l A = reading n l (rest A) +
      ∑ s ∈ range 16, horner (matrix l s) (n:ℂ)*select A s := by
  let Z := fun i j s => if i=mi s ∧ j=vj s then readMode n l i j * A i j else 0
  have u : reading n l A =
      ∑ i ∈ range (n+9+1), ∑ j ∈ range ((n+9-i)/3+1),
        (readMode n l i j * rest A i j + ∑ s ∈ range 16, Z i j s) := by
    apply sum_congr rfl
    intro i t
    apply sum_congr rfl
    intro j v
    rw [mem_range] at t v
    exact split_term A (by omega) l
  rw [u]
  simp only [sum_add_distrib]
  congr 1
  conv_lhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro s h
  have e := (size s (mem_range.mp h)).1
  unfold Z
  rw [single (show mi s+3*vj s ≤ n+9 by omega) (fun i j => readMode n l i j*A i j),
    mode_matrix _ _ _ b (mem_range.mp h)]
  rfl

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.locate
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.distinct
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.split_term
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.split_reading
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
