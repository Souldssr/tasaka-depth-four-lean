import FourWallGeometry

/-! Estimates valid on both sides of the wall. The three radii are
kept separate up to the last scalar inequality. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

namespace Wall
open Drift
variable {B H M : ℝ} {m : ℕ}
variable {b c r L : ℝ}

def cost (m : ℕ) (b c L : ℝ) :=
  12*(b+c)/(c-b)*((L-10*b)/L)^m + 2*((L-3*b)/L)^m + ((L-(c-b))/L)^m

theorem difference (h : Leader f) (p : Scale m f) (z : Peak f M) (w : Sector b c r L) :
    (c-b)*‖f ((1+r)/2:ℝ) r (-1) - f ((1+r)/2:ℝ) ((1-r)/2:ℝ) (-1)‖ ≤
      12*(b+c)*((L-10*b)^m*M) + 2*(c-b)*((L-3*b)^m*M) := by
  obtain ⟨i,j,_,_⟩ := w.radii
  have y := dilate p z.bound j
  have a := patch h (lower w (dilate p z.bound i)) w.pos.le w.gap.le
    (by norm_num) (by simpa only [Complex.ofReal_one] using reflected h w y le_rfl w.gap.le)
    (by simpa only [Complex.ofReal_one] using reflected h w y w.gap.le le_rfl)
  have e : (1-r)/2 = 1-(b+c) := by linarith only [w.sum]
  rw [← w.sum,e]
  rw [Complex.ofReal_one] at a
  rcases w.order with ⟨q,v⟩|⟨q,v⟩
  · rw [q,v,Complex.ofReal_add]
    exact a
  rw [q,v,Complex.ofReal_add,norm_sub_rev]
  exact a

theorem bound (h : Leader f) (p : Scale m f) (z : Peak f M) (w : Sector b c r L) :
    ‖f ((1+r)/2:ℝ) r (-1)‖ ≤ cost m b c L * (L^m*M) := by
  obtain ⟨_,_,i,j⟩ := w.radii
  have gap := sub_pos.mpr w.gap
  have a := difference h p z w
  have v := dilate p z.bound i _ _ _ w.partner
  rw [w.sum,show 1-(1+r)/2 = (1-r)/2 by ring,Complex.ofReal_neg,Complex.ofReal_one] at v
  have e := (norm_le_norm_sub_add (f ((1+r)/2:ℝ) r (-1))
    (f ((1+r)/2:ℝ) ((1-r)/2:ℝ) (-1))).trans (add_le_add le_rfl v)
  apply le_of_mul_le_mul_left _ gap
  rw [show (c-b)*(cost m b c L * (L^m*M)) =
        12*(b+c)*((L-10*b)^m*M) + 2*(c-b)*((L-3*b)^m*M) +
          (c-b)*((L-(c-b))^m*M) by
        unfold cost
        simp only [div_pow]
        field_simp]
  linarith only [a,mul_le_mul_of_nonneg_left e gap.le]

theorem exclude (h : Leader f) (p : Scale m f) (z : Peak f M) (w : Sector b c r L)
    (small : cost m b c L < 1) :
    ‖f ((1+r)/2:ℝ) r (-1)‖ < height ((1+r)/2) r (-1)^m*M := by
  rw [show height ((1+r)/2) r (-1) = L by rw [← w.sum,w.top]]
  exact (bound h p z w).trans_lt (mul_lt_of_lt_one_left
    (mul_pos (pow_pos w.radii.2.2.2 _) z.positive) small)

theorem eventually (w : Sector b c r L) :
    ∃ N : ℕ, ∀ m ≥ N, cost m b c L < 1 := by
  obtain ⟨i,j,k,l⟩ := w.radii
  have a := w.pos
  have t := w.gap
  have u := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg i.le l.le)
    ((div_lt_one l).mpr (by linarith))
  have v := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg j.le l.le)
    ((div_lt_one l).mpr (by linarith))
  have s := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg k.le l.le)
    ((div_lt_one l).mpr (by linarith))
  have e := ((u.const_mul (12*(b+c)/(c-b))).add (v.const_mul 2)).add s
  simp only [mul_zero,add_zero] at e
  exact Filter.eventually_atTop.1 (e.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.difference
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.bound
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.exclude
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.eventually
end Wall
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
