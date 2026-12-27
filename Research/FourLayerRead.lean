import FourLayerModes
import FourLayerHead

/-! Identify the first i+j layer with scalar readings, including the scalars at the ends. -/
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

def band (m : ℕ) (g : Tri) (t x : ℂ) :=
  ∑ i ∈ range (m+1), t^(2*i)*x^(2*(m-i))*entry g i (m-i)

theorem mono_read (i j : ℕ) (c : ℂ) :
    extract i (fun t => t^j*c) = if i = j then c else 0 := by
  have h : (fun t => t^j*c) = fun t => (Polynomial.monomial j c).eval t := by
    funext t
    simp only [eval_monomial,mul_comm c]
  rw [h,extract_eval,coeff_monomial]
  by_cases e : i = j
  · simp [e]
  simp [e,Ne.symm e]

def mono (d : Mode) (c : ℂ) : Tri := fun t x y => wave 0 d t x y * c

theorem mono_entry (d : Mode) (c : ℂ) (h : i+j ≤ d.t+d.v) :
    entry (mono d c) i j = if i = d.t ∧ j = d.v then c else 0 := by
  let A := fun y : ℂ => (1-y+y^2)^d.u*((1-y)^2)^d.v*c
  have z (y t : ℂ) : mono d c t 1 y = t^(2*d.t)*(y^(2*d.v)*A y) := by
    simp only [mono,wave,pow_zero,one_mul,one_pow,A,mul_pow,← pow_mul]
    ring
  have w : row (mono d c) i =
      fun y => if i = d.t then y^(2*d.v)*A y else 0 := by
    funext y
    simp only [row,z,mono_read,show (2*i = 2*d.t) = (i=d.t) by simp]
  rw [entry,w]
  by_cases e : i = d.t
  · have l : Poly1 A := by
      refine ⟨(1-Polynomial.X+Polynomial.X^2)^d.u*
        ((1-Polynomial.X)^2)^d.v*C c,?_⟩
      intro y
      simp only [A,eval_mul,eval_pow,eval_sub,eval_add,eval_C,eval_one,eval_X]
    simp only [e,↓reduceIte,true_and]
    by_cases a : j = d.v
    · rw [ite_eq_left a,a]
      simpa only [Nat.add_zero,extract_zero l,A,sub_zero,zero_pow (by decide : 2 ≠ 0),
        add_zero,one_pow,one_mul] using extract_shift l (2*d.v) 0
    rw [ite_eq_right a]
    exact extract_low l (by omega)
  simp only [e,false_and,↓reduceIte]
  exact map_zero (extract (2*j))

theorem band_mode (d : Mode) (c : ℂ) (h : m ≤ d.t+d.v) (t x : ℂ) :
    band m (mono d c) t x = if m = d.t+d.v then t^(2*d.t)*x^(2*d.v)*c else 0 := by
  unfold band
  by_cases e : m = d.t+d.v
  · rw [ite_eq_left e,sum_eq_single_of_mem d.t (mem_range.mpr (by omega)),
      show m-d.t = d.v by omega,mono_entry d c le_rfl,ite_eq_left ⟨rfl,rfl⟩]
    intro i w a
    simp only [mem_range] at w
    rw [mono_entry d c (by omega),ite_eq_right (by tauto),mul_zero]
  rw [ite_eq_right e]
  apply sum_eq_zero
  intro i w
  simp only [mem_range] at w
  rw [mono_entry d c (by omega),ite_eq_right (by omega),mul_zero]

theorem entry_add (f g : Tri) (i j : ℕ) :
    entry (fun t x y => f t x y + g t x y) i j = entry f i j + entry g i j := by
  have e : row (fun t x y => f t x y + g t x y) i = fun y => row f i y + row g i y :=
    funext fun y => read_plus _ _ _
  rw [entry,entry,entry,e,read_plus]

theorem band_add (m : ℕ) (f g : Tri) (t x : ℂ) :
    band m (fun t x y => f t x y + g t x y) t x = band m f t x + band m g t x := by
  simp only [band,entry_add,mul_add,sum_add_distrib]

theorem entry_zero (i j : ℕ) : entry 0 i j = 0 := by
  have v : row 0 i = 0 := by funext y; exact map_zero (extract (2*i))
  rw [entry,v,map_zero]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.mono_entry
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.band_mode
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
