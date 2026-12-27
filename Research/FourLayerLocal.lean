import FourLayerLevel

/-! The ridge controls the common limiting value of two evaluations at
fixed T and U. Both are small relative to the same cube maximum after scaling. -/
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

variable {M L : ℝ}

theorem ridge_max (h : Residue g) (z : Maximum g M) : ‖g 2 1 0‖ ≤ M := by
  have e := h.ridge 1 1
  rw [show (1:ℂ)+1=2 by norm_num,sub_self,← h.mirror 2 1 1,sub_self] at e
  have a := z.2.1 0 1 (-1) (by norm_num) (by norm_num) (by norm_num)
  rw [e]
  simpa using a

theorem cont_read (p : Poly3 g) (u v : ℝ × ℝ → ℝ) (a : Continuous u) (b : Continuous v) :
    Continuous (fun w : ℝ × ℝ => ‖g w.1 (u w) (v w)‖) := by
  have ht := poly_cont (p _ _ _ (.var 0) (.var 1) (.var 2))
  let A (w : ℝ × ℝ) : Fin 4 → ℂ := ![w.1,u w,v w,0]
  have ca : Continuous A := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [A] <;> fun_prop
  exact (ht.comp ca).norm

theorem nearby (p : Grade k g) (h : Residue g) (z : Maximum g M) (r : M < L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (2:ℝ) (2+δ), ∀ y ∈ Set.Ioo (0:ℝ) δ,
      ‖g t 1 y‖ < L ∧ ‖g t (radius y) 0‖ < L := by
  let a : ℝ × ℝ := (2,0)
  let F (w : ℝ × ℝ) := ‖g w.1 1 w.2‖
  let G (w : ℝ × ℝ) := ‖g w.1 (radius w.2) 0‖
  have f : Continuous F := by
    simpa only [Complex.ofReal_one] using cont_read p.poly (fun _ => 1) Prod.snd
      continuous_const continuous_snd
  have q : Continuous G := by
    simpa only [Complex.ofReal_zero] using cont_read p.poly (fun w => radius w.2)
      (fun _ => 0) (by unfold radius; fun_prop) continuous_const
  have e : max (F a) (G a) < L := by
    simpa [F,G,a,radius] using (ridge_max h z).trans_lt r
  have b := (f.max q).continuousAt.preimage_mem_nhds (Iio_mem_nhds e)
  obtain ⟨δ,pos,s⟩ := Metric.mem_nhds_iff.mp b
  refine ⟨δ,pos,?_⟩
  intro t ht y hy
  have d : (t,y) ∈ Metric.ball a δ := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
    dsimp [a]
    exact ⟨by rw [abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2],
      by rw [sub_zero,abs_of_pos hy.1]; exact hy.2⟩
  exact max_lt_iff.mp (show max (F (t,y)) (G (t,y)) < L from s d)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.ridge_max
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.nearby
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
