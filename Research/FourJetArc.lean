import FourJetDetect

/-! A real arc with fixed U=1. The V coordinate sweeps an interval in
every neighborhood of the contracted endpoint. -/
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

def Xr (y : ℝ) := 1 / radius y
def Yr (y : ℝ) := y / radius y
def ang (y : ℝ) := (Xr y * Yr y * (Xr y - Yr y))^2

theorem unit_arc (y : ℝ) : (Xr y : ℂ)^2 - Xr y * (Yr y:ℂ) + (Yr y : ℂ)^2 = 1 := by
  obtain ⟨e,h⟩ := radius_eq y
  unfold Xr Yr
  push_cast
  field_simp
  linear_combination -e

theorem radius_ne (y : ℝ) : radius y ≠ 0 :=
  fun h => (radius_eq y).2 (by rw [h,Complex.ofReal_zero])

theorem cont_x : Continuous Xr :=
  continuous_const.div (by unfold radius; fun_prop) radius_ne

theorem cont_y : Continuous Yr :=
  continuous_id.div (by unfold radius; fun_prop) radius_ne

theorem ang_interval {δ : ℝ} (p : 0 < δ) :
    ∃ u : ℝ, 0 < u ∧ ∀ w ∈ Set.Ioo (0:ℝ) u,
      ∃ y ∈ Set.Ioo (0:ℝ) δ, ang y = w := by
  let d := min δ 1 / 2
  have l : 0 < d := by unfold d; positivity
  have a : d < δ := by unfold d; linarith [min_le_left δ 1]
  have b : d < 1 := by unfold d; linarith [min_le_right δ 1]
  have e : ang 0 = 0 := by simp [ang,Yr]
  have f : 0 < ang d := by
    have h : Xr d - Yr d ≠ 0 := by
      rw [Xr,Yr,← sub_div]
      exact div_ne_zero (sub_pos.mpr b).ne' (radius_ne d)
    exact sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero
      (div_ne_zero one_ne_zero (radius_ne d)) (div_ne_zero l.ne' (radius_ne d))) h)
  have c : Continuous ang := ((cont_x.mul cont_y).mul (cont_x.sub cont_y)).pow 2
  refine ⟨ang d,f,?_⟩
  intro w r
  obtain ⟨y,hy,t⟩ := intermediate_value_Icc l.le c.continuousOn
    (show w ∈ Set.Icc (ang 0) (ang d) from ⟨by rw [e]; exact r.1.le,r.2.le⟩)
  have n : y ≠ 0 := by intro z; rw [z,e] at t; exact r.1.ne t
  exact ⟨y,⟨hy.1.lt_of_ne (Ne.symm n),hy.2.trans_lt a⟩,t⟩

theorem arc_bound {M L : ℝ} (p : Grade k g) (h : Residue g) (z : Maximum g M) (r : M < L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (2:ℝ) (2+δ), ∀ y ∈ Set.Ico (0:ℝ) δ,
      ‖g t (Xr y) (Yr y)‖ < L := by
  let a : ℝ × ℝ := (2,0)
  let F (w : ℝ × ℝ) := ‖g w.1 (Xr w.2) (Yr w.2)‖
  have q : Continuous F := cont_read p.poly (fun w => Xr w.2) (fun w => Yr w.2)
    (cont_x.comp continuous_snd) (cont_y.comp continuous_snd)
  have e : F a < L := by
    simpa [F,a,radius,Xr,Yr] using (ridge_max h z).trans_lt r
  obtain ⟨δ,pos,s⟩ := Metric.mem_nhds_iff.mp (q.continuousAt.preimage_mem_nhds (Iio_mem_nhds e))
  refine ⟨δ,pos,?_⟩
  intro t ht y hy
  apply s (a:=(t,y))
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
  dsimp [a]
  exact ⟨by rw [abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2],
    by rw [sub_zero,abs_of_nonneg hy.1]; exact hy.2⟩

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.unit_arc
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.ang_interval
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.arc_bound
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
