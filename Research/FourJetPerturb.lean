import FourJetAdjust

/-! Double reflection rules out the pure high power used to perturb completions of any prescribed first layers. -/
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

variable {d : ℕ}

theorem shift_early (p : Grade d f) (a : m ≤ r) (l : i+j < m) :
    entry (fun t x y => f t x y*t^(2*r)) i j = 0 := by
  have v : row (fun t x y => f t x y*t^(2*r)) i = 0 := by
    funext y
    unfold row
    simp only [mul_comm (f _ _ _)]
    exact extract_low (on_line p.poly var1 (cn1 1) (cn1 y)) (by omega : 2*i < 2*r)
  rw [entry,v,map_zero]

theorem shift_impossible (p : Grade d f) (u : f 0 1 0 ≠ 0) (l : d+7 < r) :
    ¬ Residue (fun t x y => f t x y*t^(2*r)) := by
  intro h
  have e := remove_plane (a:=r) h p (fun _ _ _ => mul_comm _ _) l 1 0
  exact u e

theorem perturb (p : Grade d f) (h : f 0 1 0 ≠ 0) (l : d+7 < r) (a : m ≤ r)
    (w : Grade r g) :
    ∃ u : Tri, Grade r u ∧ ¬Residue (fun t x y => f t x y*u t x y) ∧
      ∀ i j, i+j < m → entry (fun t x y => f t x y*u t x y) i j =
        entry (fun t x y => f t x y*g t x y) i j := by
  by_cases v : Residue (fun t x y => f t x y*g t x y)
  · let u : Tri := fun t x y => g t x y - t^(2*r)
    have q : Grade r u := w.sub (grade_power r)
    refine ⟨u,q,?_,?_⟩
    · intro e
      have m1 := sub_solution (grade_mul p w) v (grade_mul p q) e
      have z : (fun t x y => f t x y*g t x y - f t x y*u t x y) =
          (fun t x y => f t x y*t^(2*r)) := by
        funext t x y
        unfold u
        ring
      rw [z] at m1
      exact shift_impossible p h l m1
    intro i j b
    have z : row (fun t x y => f t x y*u t x y) i =
        fun y => row (fun t x y => f t x y*g t x y) i y -
          row (fun t x y => f t x y*t^(2*r)) i y := by
      funext y
      simp only [u,mul_sub,row,read_minus]
    rw [entry,z,read_minus]
    change entry (fun t x y => f t x y*g t x y) i j -
      entry (fun t x y => f t x y*t^(2*r)) i j = _
    rw [shift_early p a b,sub_zero]
  exact ⟨g,w,v,fun _ _ _ => rfl⟩

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.shift_early
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.shift_impossible
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.perturb
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
