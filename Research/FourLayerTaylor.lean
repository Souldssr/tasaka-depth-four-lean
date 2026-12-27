import FourLayerHead

/-! Extract two orders at once in the centered odd expansion. The
third binomial coefficient records the effect of the previous layer. -/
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

variable {F : ℂ → ℂ} {t x z A B : ℂ}

theorem choose_three (n : ℕ) : ((n+3).choose n : ℂ) =
    ((n:ℂ)+1)*(n+2)*(n+3)/6 := by
  have u : (n+3).choose n * Nat.factorial n * Nat.factorial 3 = Nat.factorial (n+3) := by
    simpa only [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (show n ≤ n+3 by omega)
  have v : ((n+3).choose n : ℂ) * (Nat.factorial n : ℂ) * 6 =
      (n+3:ℂ)*((n+2:ℂ)*((n+1:ℂ)*(Nat.factorial n : ℂ))) := by
    rw [show Nat.factorial 3 = 6 by decide,Nat.factorial_succ (n+2),
      Nat.factorial_succ (n+1),Nat.factorial_succ n] at u
    exact_mod_cast u
  apply mul_right_cancel₀ (show (Nat.factorial n : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero n)
  linear_combination v/6

theorem read_third (n : ℕ) (a : ℂ) :
    extract n (fun d => (d+a)^(n+3)) =
      a^3 * (((n:ℂ)+1)*(n+2)*(n+3)/6) := by
  have e : (fun d => (d+a)^(n+3)) =
      fun d => ((Polynomial.X+C a)^(n+3)).eval d := by funext d; simp
  rw [e,extract_eval,coeff_X_add_C_pow,Nat.add_sub_cancel_left,choose_three]

theorem read_second (h : Head (n+1) F B) (l : Even n)
    (v : ∀ d, F (x-d) = -F d) (z : ℂ) :
    extract n (fun d => F (d+z)) = ((n:ℂ)+1)*B*(z-x/2) := by
  have u (i : ℕ) (a : n+1 < i) := h.1.zeroAbove a
  have e := reflected_read h.1.poly u x
  rw [show (fun d => F (x-d)) = -F from funext v,map_neg,l.neg_one_pow,h.2] at e
  rw [shifted_read h.1.poly u,h.2]
  linear_combination -e/2

theorem read_two (l : Even n) (v : ∀ d, F (x-d) = -F d)
    (h : Head (n+1) (fun d => F d - A*(d-x/2)^(n+3)) B) (z : ℂ) :
    extract n (fun d => F (d+z)) =
      ((n:ℂ)+1)*B*(z-x/2)+ A*(z-x/2)^3*(((n:ℂ)+1)*(n+2)*(n+3)/6) := by
  have s : Odd (n+3) := l.add_odd (by decide : Odd 3)
  have a := read_second (x:=x) h l (by
    intro d
    rw [v,show x-d-x/2 = -(d-x/2) by ring,s.neg_pow]
    ring) z
  simp only [add_sub_assoc,read_minus,read_mul,read_third] at a
  linear_combination a

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.choose_three
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.read_two
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
