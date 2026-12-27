import FourLayerGain
import FourLayerProfile

/-! The four root count is rigid through two degrees above equality.
Subtracting the extremal form makes the axis multiplicity jump by two. -/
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

variable {S : Binary}

theorem rigid (p : Biform S) (s : ∀ c t x, S (c*t) (c*x) = c^r * S t x)
    (y : ∀ t x, S t x = S x t) (o : ∀ t x, S (-t) x = -S t x)
    (a : Axis q S) (b : Axis (q+3) (normal S))
    (h : Odd q) (e : r = 4*q+6+2*j) (l : j ≤ 1) :
    ∃ z : ℂ, ∀ t x, S t x = z * profile q j t x := by
  obtain ⟨G,u,w⟩ := a
  obtain ⟨F,v,d,z⟩ := profile_axis q j
  let c := G 0 1
  let R (t x : ℂ) := S t x - c * profile q j t x
  have pr : Biform R :=
    fun {_ _} i j' => (p i j').sub ((Poly.cn c).mul (((i.mul j').pow q).mul
      (((j'.pow 2).sub (i.pow 2)).pow (q+3)) |>.mul (((i.pow 2).add (j'.pow 2)).pow j)))
  have sr : ∀ a t x, R (a*t) (a*x) = a^r*R t x := by
    intro a t x
    unfold R
    rw [s,profile_scale,← e]
    ring
  have yr : ∀ t x, R t x = R x t := by
    intro t x
    unfold R
    rw [y t x,profile_sym h j t x]
  have ort : ∀ t x, R (-t) x = -R t x := by
    intro t x
    unfold R
    rw [o,profile_odd h]
    ring
  have ar : Axis (q+2) R := by
    refine gain_two (G:=fun t x => G t x - c*F t x)
      (fun {_ _} i j => (u i j).sub ((Poly.cn c).mul (v i j))) ?_ (by omega) sr ort h ?_
    · intro t x
      unfold R
      rw [w,z]
      ring
    rw [d,mul_one]
    exact sub_self _
  have br : Axis (q+3) (normal R) := by
    obtain ⟨A,pa,ea⟩ := b
    obtain ⟨B,pb,eb⟩ := profile_normal q j
    refine ⟨fun t x => A t x - c*B t x,fun {_ _} i j =>
      (pa i j).sub ((Poly.cn c).mul (pb i j)),?_⟩
    intro t x
    change normal S t x - c * normal (profile q j) t x = _
    rw [ea,eb]
    ring
  have n : R = 0 := by
    by_contra ne
    have := four_lines pr sr yr ort ar br ne
    omega
  exact ⟨c,fun t x => sub_eq_zero.mp (show R t x = 0 by rw [n]; rfl)⟩

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.rigid
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
