import FourWallUniform

/-! Explicit intervals, and a necessary location for any maximum
on this wall, with a single normalization throughout. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

namespace Wall
open Drift
variable {B H M : ℝ} {m : ℕ}
variable {b c r L : ℝ}

variable {n : ℕ}

def Away (n : ℕ) (r : ℝ) : Prop :=
  (14/(120*(n:ℝ)-6) ≤ r ∧ r ≤ (158*n-14)/(474*n+6)) ∨
  ((158*(n:ℝ)+12)/(474*n-12) ≤ r ∧ r ≤ (60*n-12)/(60*n+12))

def Small (f : Tri) (m : ℕ) (M r : ℝ) : Prop :=
  ‖f ((1+r)/2:ℝ) r (-1)‖ < height ((1+r)/2) r (-1)^m*M

theorem intervals (h : Leader f) (p : Scale m f) (z : Peak f M)
    (s : 1 ≤ n) (u : 63*n ≤ m) (v : Away n r) : Small f m M r := by
  have q : 1 ≤ (n:ℝ) := by exact_mod_cast s
  rcases v with ⟨i,j⟩|⟨i,j⟩
  · have y : 0 < 120*(n:ℝ)-6 := by linarith
    have a := (div_pos (by norm_num : (0:ℝ) < 14) y).trans_le i
    have t : r < 1/3 :=
      j.trans_lt ((div_lt_iff₀ (by positivity : 0 < 474*(n:ℝ)+6)).mpr (by linarith))
    rw [div_le_iff₀ y] at i
    rw [le_div_iff₀ (by positivity : 0 < 474*(n:ℝ)+6)] at j
    exact uniform h p z (left a t) s u (by linarith only [i]) (by linarith only [j])
  have y : 0 < 474*(n:ℝ)-12 := by linarith
  have a : 1/3 < r := lt_of_lt_of_le ((lt_div_iff₀ y).mpr (by linarith)) i
  have t : r < 1 :=
    j.trans_lt ((div_lt_iff₀ (by positivity : 0 < 60*(n:ℝ)+12)).mpr (by linarith))
  rw [div_le_iff₀ y] at i
  rw [le_div_iff₀ (by positivity : 0 < 60*(n:ℝ)+12)] at j
  exact uniform h p z (right a t) s u (by linarith only [j]) (by linarith only [i])

theorem initial (h : Leader f) (p : Scale m f) (z : Peak f M) (u : 63 ≤ m)
    (v : (7/57 ≤ r ∧ r ≤ 3/10) ∨ (85/231 ≤ r ∧ r ≤ 2/3)) : Small f m M r := by
  apply intervals h p z (le_refl 1) (by omega)
  norm_num [Away] at *
  exact v

theorem endpoints (h : Leader f) (z : Peak f M) (m : ℕ) :
    Small f m M 0 ∧ Small f m M 1 := by
  have q := z.positive
  constructor
  · unfold Small
    rw [Complex.ofReal_zero,h.frame.anti,h.frame.axis,neg_zero,norm_zero]
    apply mul_pos _ q
    exact pow_pos (by norm_num [height]) _
  unfold Small
  rw [show ((1+(1:ℝ))/2) = 1 by norm_num,Complex.ofReal_one,h.frame.edge,norm_zero]
  exact mul_pos (pow_pos (by norm_num [height]) _) q

theorem locate (h : Leader f) (p : Scale m f) (z : Peak f M)
    (s : 1 ≤ n) (u : 63*n ≤ m) (a : 0 ≤ r) (j : r ≤ 1)
    (v : ¬Small f m M r) :
    (0 < r ∧ (n:ℝ)*r < 2/15) ∨
    (n:ℝ)*|3*r-1| < 12/79 ∨ (r < 1 ∧ (n:ℝ)*(1-r) < 2/5) := by
  have e := endpoints h z m
  have l : 0 < r := a.lt_of_ne (by rintro rfl; exact v e.1)
  have t : r < 1 := j.lt_of_ne (by rintro rfl; exact v e.2)
  rcases lt_trichotomy r (1/3) with x|x|x
  · by_cases i : 14+6*r ≤ 120*(n:ℝ)*r
    · right
      left
      rw [abs_of_nonpos (by linarith : 3*r-1 ≤ 0)]
      by_contra! y
      exact v (uniform h p z (Wall.left l x) s u i (by linarith only [x,y]))
    exact Or.inl ⟨l,by linarith only [i,x]⟩
  · right
    left
    rw [x]
    norm_num
  by_cases i : 12+12*r ≤ 120*(n:ℝ)*((1-r)/2)
  · right
    left
    rw [abs_of_nonneg (by linarith : 0 ≤ 3*r-1)]
    by_contra! y
    exact v (uniform h p z (Wall.right x t) s u i (by linarith only [t,y]))
  exact Or.inr (Or.inr ⟨t,by linarith only [i,t]⟩)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.intervals
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.initial
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.endpoints
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.locate
end Wall
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
