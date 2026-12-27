import FourLayerEdge
import FourLayerUneven

/-! The first two dimensionally possible degrees cannot occur in
the paired equation. This is uniform in the order q on the axis. -/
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

variable {H : Binary}

theorem rule12 (z : ∀ b c, equation H b c = 0) (o : ∀ t x, H (-t) x = -H t x)
    (d : paired H 1 1 = 0) :
    10*paired H 1 2 + 2*paired H 2 3 - paired H 1 3 = 0 := by
  have v := pair_eq z o 1 2
  norm_num [weighted,normal,d] at v
  rw [show paired H 2 1 = paired H 1 2 from add_comm _ _] at v
  linear_combination v

theorem strict_four (p : Biform H) (s : ∀ c t x, H (c*t) (c*x) = c^r*H t x)
    (z : ∀ t x, equation H t x = 0) (o : ∀ t x, H (-t) x = -H t x)
    (u : ∀ t x, H t (-x) = -H t x) (ev : Even r)
    (a : Axis q (paired H)) (h : Odd q) (w : r < 4*q+10) : paired H = 0 := by
  have b := paired_bound p s z o u
  obtain ⟨f,v⟩ := b.2.2 q a
  rcases v with v|v
  · exact v
  have e : ∃ j, r = 4*q+6+2*j ∧ j ≤ 1 := by
    obtain ⟨i,d⟩ := ev
    exact ⟨(r-(4*q+6))/2,by omega,by omega⟩
  obtain ⟨j,dd,l⟩ := e
  have pp : Biform (paired H) := fun {_ _} i j => (p i j).add (p j i)
  have sp : ∀ c t x, paired H (c*t) (c*x) = c^r * paired H t x :=
    fun c t x => by simp only [paired,s,mul_add]
  have op : ∀ t x, paired H (-t) x = -paired H t x := by
    intro t x
    rw [paired,paired,o,u]
    ring
  obtain ⟨c,d⟩ := rigid pp sp (fun _ _ => add_comm _ _) op a f h dd l
  have q1 : paired H 1 1 = 0 := by simp [d,profile]
  have i := rule12 z o q1
  simp only [d] at i
  have e : c * (10*profile q j 1 2 + 2*profile q j 2 3 - profile q j 1 3) = 0 := by
    linear_combination i
  have g := (mul_eq_zero.mp e).resolve_right (profile_fail h l)
  funext t x
  rw [d,g,zero_mul]
  rfl

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.rule12
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.strict_four
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
