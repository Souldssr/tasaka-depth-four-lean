import FourWallGauge
import FourWallPatch

/-! Geometry of the wall (t,r,-1), 2t=1+r. The swapped evaluation
has height L-(c-b). The other two radii are L-3b and L-10b. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

namespace Wall
open Drift
variable {B H M : ℝ} {m : ℕ}
variable {b c r L : ℝ}

structure Sector (b c r L : ℝ) : Prop where
  pos : 0 < b
  gap : b < c
  side : b+c ≤ 1
  sum : b+c = (1+r)/2
  order : (r = c ∧ 1-(b+c) = b) ∨ (r = b ∧ 1-(b+c) = c)
  top : height (b+c) r (-1) = L
  partner : height (b+c) (1-(b+c)) (-1) ≤ L-(c-b)
  rise : 18*(b+c)+3*(c+1) ≤ L
  fall : 18*(b+c)+(5-3*b) ≤ L

theorem branch {s x : ℝ} (a : 0 ≤ s) (i : 0 ≤ x) (j : x ≤ 1) :
    height s x (-1) = 18*s + max (3*(x+1)) (5-3*x) := by
  rw [height,abs_of_nonneg a,abs_of_nonneg i,abs_neg,abs_one,
    max_eq_right (show 5*x-3*1 ≤ 5*1-3*x by linarith),mul_one]

theorem left (a : 0 < r) (u : r < 1/3) :
    Sector r ((1-r)/2) r (14+6*r) := by
  have i : 0 ≤ r+(1-r)/2 := by linarith
  refine ⟨a,by linarith,by linarith,by ring,Or.inr ⟨rfl,by ring⟩,?_,?_,by linarith,by linarith⟩
  · rw [branch i a.le (by linarith),max_eq_right (by linarith : 3*(r+1) ≤ 5-3*r)]
    ring
  rw [branch i (by linarith) (by linarith),add_max,max_le_iff]
  constructor <;> linarith

theorem right (a : 1/3 < r) (u : r < 1) :
    Sector ((1-r)/2) r r (12+12*r) := by
  have i : 0 ≤ (1-r)/2+r := by linarith
  refine ⟨by linarith,by linarith,by linarith,by ring,Or.inl ⟨rfl,by ring⟩,?_,?_,by linarith,by linarith⟩
  · rw [branch i (by linarith) u.le,max_eq_left (by linarith : 5-3*r ≤ 3*(r+1))]
    ring
  rw [branch i (by linarith) (by linarith),add_max,max_le_iff]
  constructor <;> linarith

theorem Sector.radii (w : Sector b c r L) :
    0 < L-10*b ∧ 0 < L-3*b ∧ 0 < L-(c-b) ∧ 0 < L := by
  have i := w.rise
  have j := w.gap
  have k := w.pos
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem lower (w : Sector b c r L) (z : Envelope f (L-10*b) B) :
    Lower f b c 1 B := by
  intro t x y ht hx hy
  have i := w.pos
  have j := w.side
  have p := w.rise
  have q := w.fall
  have v := abs_nonneg x
  have u := abs_nonneg y
  apply z
  rw [fits]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem reflected (h : Leader f) (w : Sector b c r L) (z : Envelope f (L-3*b) B)
    {x : ℝ} (a : b ≤ x) (l : x ≤ c) : ‖f (b+c) x 1‖ ≤ B := by
  have i := w.pos
  have j := w.side
  have p := w.rise
  have q := w.fall
  have e := z (b+c) x (x-1) (by
    rw [fits,abs_of_nonneg (by linarith : 0 ≤ b+c),abs_of_nonneg (by linarith : 0 ≤ x),
      abs_of_nonpos (by linarith : x-1 ≤ 0)]
    exact ⟨by linarith,by linarith,by linarith⟩)
  push_cast at e
  rwa [h.frame.mirror,norm_neg] at e

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.left
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.right
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.lower
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.reflected
end Wall
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
