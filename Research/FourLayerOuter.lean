import FourLayerStrict

/-! On the leading layer the outer comparisons with 4i+5 ≤ m suffice.
In particular, there are no comparisons to check for m at most four. -/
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

theorem strict_layer (p : Grade k g) (h : Residue g) (l : m ≤ k) (u : Before k m g)
    (a : Axis q (paired (leadBand m g))) (o : Odd q) (w : 2*m+4 < 4*q+10) :
    paired (leadBand m g) = 0 := by
  have v := filtered p u
  have y : Leader (dress g) := (leader_quotient _).mpr ⟨g,h,rfl⟩
  have z := (laws p h l u).2
  rw [← identify v] at a z ⊢
  have s := Drift.dressed_scale p
  have b : 2*(k-m)+9 ≤ 2*k+13 := by omega
  have f : Biform (tip (dress g) (2*(k-m)+9)) := by
    have t : tip (dress g) (2*(k-m)+9) =
        fun x y => slice (dress g) (2*(k-m)+9) 1 x y 0 :=
      funext fun x => funext fun y => (slice_axis _ _ x y).symm
    rw [t]
    exact fun {_ _} i j => slice_poly y.frame.poly _ _ _ _ _ i j (.cn 0)
  have e : Odd (2*(k-m)+9) := ⟨k-m+4,by omega⟩
  refine strict_four (r:=2*m+4) f ?_ z (tip_first y.frame _) (tip_second y.frame e)
    ⟨m+2,by omega⟩ a o w
  intro c t x
  have d := slice_scale y.frame.poly s b 1 c t x 0
  rwa [mul_zero,slice_axis,slice_axis,show 2*k+13-(2*(k-m)+9)=2*m+4 by omega] at d

theorem strong_outer (p : Grade k g) (h : Residue g) (l : m ≤ k) (u : Before k m g)
    (v : ∀ i, 4*i+5 ≤ m → entry g i (m-i) = entry g (m-i) i)
    (i : ℕ) (a : i ≤ m) : entry g i (m-i) = entry g (m-i) i := by
  let s := (m-1)/4
  have r : ∀ i < s, gapAt g m i = 0 :=
    fun j w => sub_eq_zero.mpr (v j (by unfold s at w; omega))
  have d := strict_layer p h l u (gain_axis r) ⟨s,rfl⟩ (by unfold s; omega)
  exact sub_eq_zero.mp (gap_zero d a)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.strict_layer
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.strong_outer
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
