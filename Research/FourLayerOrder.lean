import FourLayerLaws

/-! The first layer has a separate degree bound when its smallest index
is large. The scalar sequence can also be used in reverse order. -/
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

variable {v : ℕ → ℂ}

def fan (m : ℕ) (v : ℕ → ℂ) (t x : ℂ) :=
  ∑ i ∈ range (m+1), t^(2*i)*x^(2*(m-i))*v i

def crest (m : ℕ) (v : ℕ → ℂ) (t x : ℂ) := rim t x * fan m v t x

def short (m a : ℕ) (v : ℕ → ℂ) (t x : ℂ) :=
  ∑ i ∈ range (m+1), t^(2*i-2*a)*x^(2*(m-i))*v i

def strip (m a : ℕ) (v : ℕ → ℂ) (t x : ℂ) := (-2)*x*(t^2-x^2)*short m a v t x

theorem strip_eq (e : ∀ i < a, v i = 0) (t x : ℂ) :
    crest m v t x = t^(2*a+1)*strip m a v t x := by
  have b : fan m v t x = t^(2*a)*short m a v t x := by
    rw [fan,short,mul_sum]
    apply sum_congr rfl
    intro i _
    rcases lt_or_ge i a with l|l
    · simp [e _ l]
    rw [← mul_assoc,← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega)]
  rw [crest,b,rim,strip,pow_succ]
  ring

theorem cap_power {t : ℂ → ℂ} (e : Cap 1 t) (i : ℕ) :
    Cap i (fun u => t u^i) := by
  induction i with
  | zero => simp only [pow_zero]; exact Cap.const _ _
  | succ i ih => simp only [pow_succ]; exact ih.mul e

theorem cap_sum (s : ℕ → ℂ → ℂ) (p : ∀ i ∈ range n, Cap r (s i)) :
    Cap r (fun t => ∑ i ∈ range n, s i t) := by
  induction n with
  | zero =>
    simp only [range_zero,sum_empty]
    exact Cap.const _ _
  | succ n ih =>
    simp only [sum_range_succ]
    exact (ih (fun i w => p i (by simp only [mem_range] at w ⊢; omega))).add
      (p n (by simp))

theorem strip_lines (e : ∀ i < a, v i = 0) : Lines (2*(m-a)+3) (strip m a v) := by
  intro t x h l
  have b : Cap (2*(m-a)) (fun u => short m a v (t u) (x u)) := by
    apply cap_sum (fun i u => t u^(2*i-2*a)*x u^(2*(m-i))*v i)
    intro i w
    rw [mem_range] at w
    rcases lt_or_ge i a with j|j
    · simp only [e i j,mul_zero]
      exact Cap.const _ _
    exact ((((cap_power h (2*i-2*a)).mul (cap_power l (2*(m-i)))).mul
      (Cap.const 0 (v i))).mono (by omega))
  exact ((((l.times (-2)).mul ((cap_power h 2).sub (cap_power l 2))).mul b).mono
    (by omega))

theorem crest_odd (m : ℕ) (v : ℕ → ℂ) (t x : ℂ) : crest m v t (-x) = -crest m v t x := by
  have b (j : ℕ) : (-x)^(2*j) = x^(2*j) := by rw [pow_mul,neg_sq,← pow_mul]
  simp only [crest,rim,fan,b,neg_sq]
  ring

theorem fan_read (v : ℕ → ℂ) (a : i ≤ m) :
    extract (2*(m-i)) (fan m v 2) = 2^(2*i)*v i := by
  have w : fan m v 2 = ∑ j ∈ range (m+1), (fun x : ℂ => x^(2*(m-j))*(2^(2*j)*v j)) := by
    funext t
    simp only [fan,Finset.sum_apply]
    apply sum_congr rfl
    intro j _
    ring
  rw [w,map_sum,sum_eq_single_of_mem i (mem_range.mpr (by omega)),read_pow]
  intro j w h
  rw [mem_range] at w
  rw [mono_read,ite_eq_right (by omega)]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.strip_lines
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.fan_read
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
