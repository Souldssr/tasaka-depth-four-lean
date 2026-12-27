import FourCrownCover
import FourCrownNine
import FourCrownSmall
import FourCrownParts

/-! At all weights, the first six even homogeneous parts of any residual
solution vanish. Each certified angular space also allows arbitrary
polynomial dependence on the energy. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

theorem certified_small (k : ℕ) (le : k ≤ 5) : Certified k := by
  interval_cases k
  · exact ⟨1,fun j => D0.modes j.val,by decide +kernel,by decide +kernel,D0.injective⟩
  · exact ⟨2,fun j => D1.modes j.val,by decide +kernel,by decide +kernel,D1.injective⟩
  · exact ⟨3,fun j => D2.modes j.val,by decide +kernel,by decide +kernel,D2.injective⟩
  · exact ⟨5,fun j => D3.modes j.val,by decide +kernel,by decide +kernel,D3.injective⟩
  · exact ⟨7,fun j => D4.modes j.val,by decide +kernel,by decide +kernel,D4.injective⟩
  · exact ⟨9,fun j => D5.modes j.val,by decide +kernel,by decide +kernel,D5.injective⟩

theorem angular_series {n k : ℕ} (le : k ≤ 5) (A : Fin n → Tri)
    (p : ∀ i, Grade k (A i))
    (h : Residue (fun t x y => ∑ i, timesQ i.val (A i) t x y)) : ∀ i, A i = 0 :=
  (certified_small k le).kill_series A p h

theorem part_grade (h : Residue g) (k : ℕ) : Grade k (part (2*k) g) :=
  ⟨part_inv h.toInvariant _,part_scale h.poly _⟩

theorem kill_grade {k : ℕ} (c : Certified k) (h : Residue g) (p : Grade k g) : g = 0 := by
  apply c.kill p 0
  have e : timesQ 0 g = g := by funext t x y; simp [timesQ]
  rwa [e]

theorem parts_zero (h : Residue g) {k : ℕ} (le : k ≤ 5) : part (2*k) g = 0 :=
  kill_grade (certified_small k le) (part_residue h _) (part_grade h k)

theorem no_low_factor (h : Residue g) (z : g ≠ 0)
    {k : ℕ} (le : k ≤ 5) (m : ℕ) (p : Grade k f) : g ≠ timesQ m f := by
  intro e
  rw [e] at h z
  have v := (certified_small k le).kill p m h
  apply z
  rw [v]
  funext t x y
  simp [timesQ]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.certified_small
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.angular_series
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.parts_zero
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.no_low_factor
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
