import FourLayerBand

/-! Subtract the universal leading odd power about y=x/2.
The next coefficient is obtained by telescoping four quadratic factors. -/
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

def quad (c a y : ℂ) := (y-c)^2-a^2

theorem quad_head (c a : ℂ) : Head 2 (quad c a) 1 := by
  rw [show quad c a = fun y => (y-(c+a))*(y-(c-a)) by funext y; unfold quad; ring]
  exact of_bar ((bar _).mul (bar _))

theorem sub_four (c a b d e : ℂ) :
    Head 7 (fun y => (y-c)*quad c a y*quad c b y*quad c d y*quad c e y - (y-c)^9)
      (-a^2-b^2-d^2-e^2) := by
  have z := of_bar (bar c)
  have r := ((Head.const (-a^2)).mul (z.pow 1)).mul (quad_head c b)
  have s := ((Head.const (-b^2)).mul (z.pow 3)).mul (quad_head c d)
  have i := ((Head.const (-d^2)).mul (z.pow 5)).mul (quad_head c e)
  have j := (Head.const (-e^2)).mul (z.pow 7)
  have l := (((r.mul (quad_head c d)).mul (quad_head c e)).add
    (s.mul (quad_head c e))).add i
  convert l.add j using 1
  · funext y
    unfold quad
    ring
  ring

def rem (k : ℕ) (t x y : ℂ) :=
  shell t x y * (x^2-x*y+y^2)^k - rim t x * (y-x/2)^(2*k+9)

def correction (k : ℕ) (t x : ℂ) :=
  rim t x * (((3:ℂ)/4*k-3)*x^2 - 2*t^2)

theorem rem_head (k : ℕ) (t x : ℂ) : Head (2*k+7) (rem k t x) (correction k t x) := by
  induction k with
  | zero =>
    have b := (Head.const (rim t x)).mul
      (sub_four (x/2) (x/2) (3*x/2) (t+x/2) (t-x/2))
    convert b using 1
    · funext y
      simp only [rem,shell,fence,disc,rim,quad,Nat.mul_zero,Nat.zero_add,pow_zero]
      ring
    simp only [correction,Nat.cast_zero]
    ring
  | succ k ih =>
    have b := (Head.const ((3:ℂ)/4*x^2*rim t x)).mul ((of_bar (bar (x/2))).pow (2*k+9))
    rw [zero_add,mul_one,one_pow,mul_one] at b
    rw [show 2*(k+1)+7=2*k+9 by omega]
    convert (ih.mul (hU x)).add b using 1
    · funext y
      rw [rem,rem,show 2*(k+1)+9=2*k+9+2 by omega,pow_add _ (2*k+9) 2,pow_succ _ k]
      ring
    simp only [correction,Nat.cast_add,Nat.cast_one]
    ring

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.sub_four
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.rem_head
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
