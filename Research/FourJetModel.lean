import FourJetFreedom
import FourJetCurve

/-! The arc estimates and non-affineness already follow from the boundary values and the coefficient of T V^2, without the six-term hypothesis. -/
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

variable {A : Coeff}

theorem differs12 (h : 7 ≤ k) (v : A 1 2 ≠ 0) : ¬ Thin k (series k A) := by
  rintro ⟨B,e,u⟩
  have z : series k (fun i j => A i j-B i j) = 0 := by
    have r : series k (fun i j => A i j-B i j) =
        fun t x y => series k A t x y - series k B t x y := by
      funext t x y
      simp only [series,mul_sub,sum_sub_distrib]
    rw [r,e]
    funext t x y
    exact sub_self _
  have b : Before k 4 (series k (fun i j => A i j-B i j)) := by
    intro i j _ _
    rw [z,entry_zero]
  have a : A 1 2 - B 1 2 = 0 := (before_iff _ _ _).mp b 1 2 (by decide) (by omega)
  exact v ((sub_eq_zero.mp a).trans (u 1 2 (by omega) le_rfl (by decide)))

theorem bend_of_wide (p : Grade k g) (ne : ¬Thin k g) {δ : ℝ} (e : 0 < δ) :
    Bent g δ := by
  intro c
  by_contra! w
  obtain ⟨u,d,z⟩ := ang_interval e
  obtain ⟨x,r,v⟩ := z (u/2) ⟨by linarith,by linarith⟩
  have f : (ang x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by rw [v]; positivity)
  obtain ⟨A,rfl⟩ := represent p
  apply ne
  apply thin_of_rectangle (a:=fun t => sample (series k A) t 0)
    (b:=fun t => adjusted (series k A) c t x / ang x) (c:=c)
    (show (2:ℝ) < 2+δ by linarith) d
  intro t i a j
  obtain ⟨y,s,rfl⟩ := z a j
  rw [← on_arc]
  apply mul_left_cancel₀ f
  have u := w t i x r y s
  unfold model
  rw [pow_zero,one_mul,pow_one,mul_add,mul_add,mul_left_comm (ang x:ℂ) (ang y:ℂ),
    mul_div_cancel₀ _ f]
  unfold adjusted at u ⊢
  linear_combination u

theorem local_model (p : Grade k g) (ne : ¬Thin k g) (a : g 2 1 0 = 0)
    {M : ℝ} (v : Maximum g M) : ArcTest k g M := by
  intro L l ε e
  let b : ℝ × ℝ := (2,0)
  let F (w : ℝ × ℝ) := ‖g w.1 (Xr w.2) (Yr w.2)‖
  have q : Continuous F := cont_read p.poly (fun w => Xr w.2) (fun w => Yr w.2)
    (cont_x.comp continuous_snd) (cont_y.comp continuous_snd)
  have u : F b < L := by simpa [F,b,radius,Xr,Yr,a] using v.1.trans l
  obtain ⟨r,h,s⟩ := Metric.mem_nhds_iff.mp (q.continuousAt.preimage_mem_nhds (Iio_mem_nhds u))
  have t : 0 < min r ε := by positivity
  refine ⟨_,t,min_le_right _ _,bend_of_wide p ne t,?_⟩
  intro t ht y hy
  have l : 0 < t := by linarith [ht.1]
  have j := Network.divide_height p t t (Xr y) (Yr y) l
  rw [div_self l.ne',Complex.ofReal_one] at j
  rw [j]
  apply div_lt_div_of_pos_right _ (by positivity)
  apply s (a:=(t,y))
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
  dsimp [b]
  exact ⟨by rw [abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2,min_le_left r ε],
    by rw [sub_zero,abs_of_nonneg hy.1]; exact hy.2.trans_le (min_le_left _ _)⟩

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.differs12
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.bend_of_wide
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.local_model
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
