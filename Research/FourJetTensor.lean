import FourJetDetect

/-! On U=1, read V as a free variable. Agreement with an arbitrary affine
law plus a constant multiple of V squared on an open rectangle forces zero. -/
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

def chart (k : ℕ) (A : Coeff) (t w : ℂ) : ℂ :=
  ∑ i ∈ range (k+1), ∑ j ∈ range ((k-i)/3+1), w^j * (t^(2*i)*A i j)

def cut (k : ℕ) (A : Coeff) (j : ℕ) (t : ℂ) :=
  ∑ i ∈ range (k+1), if j < (k-i)/3+1 then t^(2*i)*A i j else 0

theorem chart_poly (k : ℕ) (A : Coeff) (t : ℂ) : Poly1 (chart k A t) := by
  refine ⟨∑ i ∈ range (k+1), ∑ j ∈ range ((k-i)/3+1),
    Polynomial.X^j * Polynomial.C (t^(2*i)*A i j),?_⟩
  intro w
  simp only [chart,eval_finsetSum,eval_mul,eval_pow,eval_X,eval_C]

theorem cut_poly (k : ℕ) (A : Coeff) (j : ℕ) : Poly1 (cut k A j) := by
  refine ⟨∑ i ∈ range (k+1), if j < (k-i)/3+1 then
    Polynomial.X^(2*i)*Polynomial.C (A i j) else 0,?_⟩
  intro t
  rw [cut,eval_finsetSum]
  apply sum_congr rfl
  intro i _
  split <;> simp only [eval_mul,eval_pow,eval_X,eval_C,eval_zero]

theorem chart_read (k : ℕ) (A : Coeff) (j : ℕ) (t : ℂ) :
    extract j (chart k A t) = cut k A j t := by
  have e : chart k A t = ∑ i ∈ range (k+1), ∑ r ∈ range ((k-i)/3+1),
      fun w : ℂ => w^r*(t^(2*i)*A i r) := by
    funext w
    simp only [chart,Finset.sum_apply]
  rw [e,map_sum,cut]
  apply sum_congr rfl
  intro i l
  rw [map_sum]
  split
  · rename_i h
    rw [sum_eq_single_of_mem j (mem_range.mpr h),read_pow]
    intro r _ ne
    rw [mono_read,ite_eq_right ne.symm]
  rename_i h
  apply sum_eq_zero
  intro r a
  rw [mem_range] at a
  rw [mono_read,ite_eq_right (by omega)]

theorem cut_read (A : Coeff) (l : i+3*j ≤ k) :
    extract (2*i) (cut k A j) = A i j := by
  let z (b : ℕ) := if j < (k-b)/3+1 then A b j else 0
  have e : cut k A j = ∑ b ∈ range (k+1), fun t : ℂ => t^(2*b)*z b := by
    funext w
    simp only [cut,z,Finset.sum_apply,mul_ite,mul_zero]
  rw [e,map_sum,sum_eq_single_of_mem i (mem_range.mpr (by omega)),read_pow]
  · exact ite_eq_left (by omega)
  intro b _ ne
  rw [mono_read,ite_eq_right (by omega)]

def model (a b c w : ℂ) := w^0*a + w^1*b + w^2*c

theorem model_poly (a b c : ℂ) : Poly1 (model a b c) := by
  refine ⟨Polynomial.C a + Polynomial.X * Polynomial.C b + Polynomial.X^2 * Polynomial.C c,?_⟩
  intro z
  simp only [model,pow_one,pow_zero,one_mul,eval_add,eval_mul,eval_pow,eval_X,eval_C]

theorem thin_of_rectangle {A : Coeff} {a b : ℝ → ℂ} {c : ℂ}
    {l r u v : ℝ} (d : l < r) (e : u < v)
    (w : ∀ t ∈ Set.Ioo l r, ∀ y ∈ Set.Ioo u v, chart k A t y = model (a t) (b t) c y) :
    Thin k (series k A) := by
  refine ⟨A,rfl,?_⟩
  intro i j h f z
  have m : cut k A j = fun _ => if j=2 then c else 0 := by
    apply interval_eq d (cut_poly _ _ _) (cn1 _)
    intro t o
    have n := interval_eq e (chart_poly k A t) (model_poly (a t) (b t) c) (w t o)
    rw [← chart_read,n]
    unfold model
    simp only [read_plus,mono_read,ite_eq_right (show j ≠ 0 by omega),
      ite_eq_right (show j ≠ 1 by omega),zero_add]
  rw [← cut_read A h,m]
  by_cases q : j=2
  · rw [ite_eq_left q]
    change extract (2*i) (fun w : ℂ => c) = 0
    simpa using (mono_read (2*i) 0 c).trans (ite_eq_right (by omega))
  rw [ite_eq_right q]
  exact map_zero _

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.chart_read
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.cut_read
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.thin_of_rectangle
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
