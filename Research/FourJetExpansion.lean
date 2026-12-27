import FourLayerCriterion

/-! Coefficients in T,U,V. The triangular index set is encoded directly
in the summation ranges. No uniqueness hypothesis on a decomposition is needed. -/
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

abbrev Coeff := ℕ → ℕ → ℂ

def modes (k i j : ℕ) : Mode := ⟨i,k-(i+3*j),j⟩
def series (k : ℕ) (A : Coeff) : Tri := fun t x y =>
  ∑ i ∈ range (k+1), ∑ j ∈ range ((k-i)/3+1), wave 0 (modes k i j) t x y * A i j

variable {A : Coeff}

theorem single (e : i+3*j ≤ k) (F : ℕ → ℕ → ℂ) :
    (∑ a ∈ range (k+1), ∑ b ∈ range ((k-a)/3+1),
      if a=i ∧ b=j then F a b else 0) = F i j := by
  rw [sum_eq_single_of_mem i (mem_range.mpr (by omega))]
  · rw [sum_eq_single_of_mem j (mem_range.mpr (by omega)),ite_eq_left ⟨rfl,rfl⟩]
    intro b _ ne
    rw [ite_eq_right (by tauto)]
  intro a _ ne
  simp [ne]

theorem represent (p : Grade k g) : ∃ A, g = series k A := by
  apply p.generated (fun f => ∃ A, f = series k A)
  · exact ⟨fun _ _ => 0,by funext t x y; simp [series]⟩
  · rintro f g ⟨A,rfl⟩ ⟨B,rfl⟩
    exact ⟨fun i j => A i j + B i j,by funext t x y; simp only [series,mul_add,sum_add_distrib]⟩
  intro d e c
  unfold Mode.degree at e
  refine ⟨fun i j => if i=d.t ∧ j=d.v then c else 0,?_⟩
  funext t x y
  simp only [series,mul_ite,mul_zero]
  rw [single (show d.t+3*d.v ≤ k by omega) (fun i j => wave 0 (modes k i j) t x y*c)]
  rw [show modes k d.t d.v = d by cases d; simp only [modes] at *; congr; omega]

theorem read_series (k : ℕ) (A : Coeff) (i j : ℕ) :
    entry (series k A) i j = ∑ a ∈ range (k+1), ∑ b ∈ range ((k-a)/3+1),
      entry (mono (modes k a b) (A a b)) i j := by
  have e : row (series k A) i = ∑ a ∈ range (k+1), ∑ b ∈ range ((k-a)/3+1),
      row (mono (modes k a b) (A a b)) i := by
    funext y
    have u : (fun t => series k A t 1 y) = ∑ a ∈ range (k+1), ∑ b ∈ range ((k-a)/3+1),
        fun t => mono (modes k a b) (A a b) t 1 y := by
      funext t
      simp only [series,Finset.sum_apply,mono]
    simp only [row,u,map_sum,Finset.sum_apply]
  simp only [entry,e,map_sum]

def Lower (k m : ℕ) (A : Coeff) := ∀ i j, i+j < m → i+3*j ≤ k → A i j = 0

theorem layer_read (v : Lower k m A) (a : i+j=m) (b : i+3*j ≤ k) :
    entry (series k A) i j = A i j := by
  rw [read_series,← single b A]
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  simp only [mem_range] at hx hy
  rcases lt_or_ge (x+y) m with l|l
  · have z : mono (modes k x y) (A x y) = 0 := by
      funext t u w
      simp [mono,v x y l (by omega)]
    rw [z,entry_zero,ite_eq_right (by omega)]
  rw [mono_entry _ _ (by simp only [modes]; omega)]
  by_cases v : x=i ∧ y=j
  · rw [ite_eq_left (show i = (modes k x y).t ∧ j = (modes k x y).v from
      ⟨v.1.symm,v.2.symm⟩),ite_eq_left v]
  rw [ite_eq_right (show ¬(i = (modes k x y).t ∧ j = (modes k x y).v) from
    fun z => v ⟨z.1.symm,z.2.symm⟩),ite_eq_right v]

theorem before_iff (k m : ℕ) (A : Coeff) : Before k m (series k A) ↔ Lower k m A := by
  constructor
  · intro h
    have w (d : ℕ) (l : d ≤ m) : Lower k d A := by
      induction d with
      | zero => exact fun _ _ u => by omega
      | succ d ih =>
        intro i j a b
        rcases lt_or_eq_of_le (show i+j ≤ d by omega) with f|f
        · exact ih (by omega) _ _ f b
        rw [← layer_read (ih (by omega)) f b]
        exact h i j (by omega) b
    exact w m le_rfl
  intro h i j l b
  rw [layer_read (m:=i+j) (fun x y u => h x y (by omega)) rfl b,h i j l b]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.represent
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.read_series
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.layer_read
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.before_iff
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
