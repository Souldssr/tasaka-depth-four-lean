import FourLayerSwap

/-! Extremal four-line forms. The remaining even symmetric degree is
zero or two. Neither candidate satisfies the paired equation. -/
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

def profile (q j : ℕ) (t x : ℂ) := (t*x)^q * (x^2-t^2)^(q+3) * (t^2+x^2)^j

theorem profile_axis (q j : ℕ) :
    ∃ G, Biform G ∧ G 0 1 = 1 ∧ ∀ t x, profile q j t x = t^q * G t x := by
  refine ⟨fun t x => x^q*(x^2-t^2)^(q+3)*(t^2+x^2)^j,?_,by simp,?_⟩
  · exact fun {_ _} i b => ((b.pow q).mul (((b.pow 2).sub (i.pow 2)).pow _)).mul
      (((i.pow 2).add (b.pow 2)).pow _)
  simp only [profile,mul_pow,mul_assoc,implies_true]

theorem profile_normal (q j : ℕ) : Axis (q+3) (normal (profile q j)) := by
  refine ⟨fun t x => (x*(x+t))^q*(x+x+t)^(q+3)*(x^2+(x+t)^2)^j,?_,?_⟩
  · exact fun {_ _} i b => (((b.mul (b.add i)).pow _).mul (((b.add b).add i).pow _)).mul
      (((b.pow 2).add ((b.add i).pow 2)).pow _)
  intro t x
  rw [normal,profile,show (x+t)^2-x^2=t*(x+x+t) by ring,mul_pow t (x+x+t)]
  ring

theorem profile_scale (q j : ℕ) (c t x : ℂ) :
    profile q j (c*t) (c*x) = c^(4*q+6+2*j)*profile q j t x := by
  rw [profile,profile,show c*t*(c*x)=c^2*(t*x) by ring,
    show (c*x)^2-(c*t)^2=c^2*(x^2-t^2) by ring,
    show (c*t)^2+(c*x)^2=c^2*(t^2+x^2) by ring,
    mul_pow (c^2),mul_pow (c^2),mul_pow (c^2),← pow_mul,← pow_mul,← pow_mul,
    show 4*q+6+2*j=2*q+2*(q+3)+2*j by omega,pow_add,pow_add]
  ring

theorem profile_sym (h : Odd q) (j : ℕ) (t x : ℂ) : profile q j t x = profile q j x t := by
  have a : Even (q+3) := h.add_odd (by decide : Odd 3)
  rw [profile,profile,mul_comm t x,add_comm (t^2),show x^2-t^2= -(t^2-x^2) by ring,
    a.neg_pow]

theorem profile_odd (h : Odd q) (j : ℕ) (t x : ℂ) : profile q j (-t) x = -profile q j t x := by
  rw [profile,profile,neg_mul,h.neg_pow,neg_sq,neg_mul,neg_mul]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.profile_axis
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.profile_normal
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.profile_scale
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.profile_sym
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.profile_odd
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
