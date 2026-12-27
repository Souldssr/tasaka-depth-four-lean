import Mathlib.Analysis.Complex.JensenFormula

namespace TasakaFour
noncomputable section
open Real Metric Filter InnerProductSpace MeasureTheory Polynomial
open scoped ComplexConjugate
variable {u : ℂ}

/-! The logarithm of the modulus of a polynomial admits a Poisson
majorant. We peel off the zeros on the closed disk one by one. -/

def kernel (u : ℂ) := poissonKernel 0 u

theorem kernel_cont (hu : ‖u‖ < 1) :
    ContinuousOn (kernel u) (sphere (0:ℂ) |(1:ℝ)|) := by
  rw [kernel,poissonKernel_eq_re_herglotzRieszKernel]
  have hn : u ∉ sphere (0:ℂ) |(1:ℝ)| := by
    simpa only [mem_sphere,dist_zero_right,abs_one] using hu.ne
  exact Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hn)

private theorem analytic_poly (p : ℂ[X]) (z : ℂ) :
    AnalyticAt ℂ (fun t => p.eval t) z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq
  | monomial i a =>
    simp only [eval_monomial]
    fun_prop

def logPoly (u : ℂ) (p : ℂ[X]) : ℂ → ℝ :=
  kernel u • (fun t => Real.log ‖p.eval t‖)

theorem logPoly_int (hu : ‖u‖ < 1) (p : ℂ[X]) : CircleIntegrable (logPoly u p) 0 1 := by
  have e : AnalyticOnNhd ℂ (fun t => p.eval t) (sphere 0 |(1:ℝ)|) := fun z _ =>
    analytic_poly p z
  exact e.meromorphicOn.circleIntegrable_log_norm.continuousOn_smul (kernel_cont hu)

private theorem reflected (a w : ℂ) :
    ‖1-conj a*w‖^2 - ‖w-a‖^2 = (1-‖w‖^2)*(1-‖a‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im]
  ring

private theorem root_bound (hu : ‖u‖ < 1) {a : ℂ} (ha : ‖a‖ ≤ 1) (ne : u-a ≠ 0) :
    Real.log ‖u-a‖ ≤ circleAverage (logPoly u (X-C a)) 0 1 := by
  have hball : u ∈ ball (0:ℂ) 1 := by simpa only [mem_ball,dist_zero_right] using hu
  rcases ha.eq_or_lt with e | e
  · simp only [logPoly,kernel,eval_sub,eval_X,eval_C,poissonKernel_eq_re_herglotzRieszKernel]
    exact (circleAverage_re_herglotzRieszKernel_mul_log₀
      (by simpa only [mem_sphere,dist_zero_right] using e) hball).ge
  · have hr : HarmonicOnNhd (fun z => Real.log ‖1 - conj a * z‖) (closedBall (0:ℂ) 1) := by
      intro z hz
      apply AnalyticAt.harmonicAt_log_norm (by fun_prop)
      have hz' : ‖z‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hz
      have hl : ‖conj a*z‖ < 1 := by
        rw [norm_mul,Complex.norm_conj]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hz') e
      exact sub_ne_zero.mpr fun h => (norm_one (α:=ℂ)).not_lt (h.symm ▸ hl)
    have hm : ‖u-a‖ ≤ ‖1-conj a*u‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      have k : 0 ≤ (1-‖u‖^2)*(1-‖a‖^2) :=
        mul_nonneg (by nlinarith [norm_nonneg u]) (by nlinarith [norm_nonneg a])
      linarith only [reflected a u,k]
    refine (Real.log_le_log (norm_pos_iff.mpr ne) hm).trans ?_
    rw [← hr.circleAverage_poissonKernel_smul hball]
    apply le_of_eq
    apply circleAverage_congr_sphere
    intro z hz
    have z1 : ‖z‖ = 1 := by simpa only [mem_sphere,dist_zero_right,abs_one] using hz
    have hz' : ‖1-conj a*z‖ = ‖z-a‖ := by
      have eq := reflected a z
      rw [z1] at eq
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith only [eq])
    simp only [logPoly,kernel,Pi.smul_apply',eval_sub,eval_X,eval_C,hz']

private theorem log_product (hu : ‖u‖ < 1) {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    circleAverage (logPoly u (p*q)) 0 1 =
      circleAverage (logPoly u p) 0 1 + circleAverage (logPoly u q) 0 1 := by
  rw [← circleAverage_add (logPoly_int hu p) (logPoly_int hu q)]
  apply circleAverage_congr_codiscreteWithin _ one_ne_zero
  filter_upwards [compl_finite_mem_codiscreteWithin (finite_setOfPred_isRoot hp),
    compl_finite_mem_codiscreteWithin (finite_setOfPred_isRoot hq)] with z hz hw
  change p.eval z ≠ 0 at hz
  change q.eval z ≠ 0 at hw
  simp only [logPoly,Pi.smul_apply',Pi.add_apply,eval_mul,norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hw),smul_add]

theorem log_poly_bound (hu : ‖u‖ < 1) (p : ℂ[X]) (hne : p.eval u ≠ 0) :
    Real.log ‖p.eval u‖ ≤ circleAverage (logPoly u p) 0 1 := by
  induction p using WellFounded.induction (measure (fun p : ℂ[X] => p.natDegree)).wf with
  | h p ih =>
    by_cases h : ∃ a : ℂ, ‖a‖ ≤ 1 ∧ p.IsRoot a
    · obtain ⟨a,ha,root⟩ := h
      obtain ⟨s,rfl⟩ := dvd_iff_isRoot.mpr root
      rw [eval_mul,eval_sub,eval_X,eval_C] at hne
      have he := left_ne_zero_of_mul hne
      have hf := right_ne_zero_of_mul hne
      have hs : s ≠ 0 := fun t => hf (by rw [t,eval_zero])
      have smaller : s.natDegree < ((X-C a)*s).natDegree := by
        rw [natDegree_mul (X_sub_C_ne_zero a) hs,natDegree_X_sub_C]
        omega
      have b := ih s smaller hf
      rw [log_product hu (X_sub_C_ne_zero a) hs,eval_mul,eval_sub,eval_X,eval_C,norm_mul,
        Real.log_mul (norm_ne_zero_iff.mpr he) (norm_ne_zero_iff.mpr hf)]
      exact add_le_add (root_bound hu ha he) b
    · have harm : HarmonicOnNhd (fun z => Real.log ‖p.eval z‖) (closedBall (0:ℂ) 1) := by
        intro z hz
        exact (analytic_poly p z).harmonicAt_log_norm fun e =>
          h ⟨z,by simpa only [mem_closedBall,dist_zero_right] using hz,e⟩
      exact (harm.circleAverage_poissonKernel_smul (w:=u)
        (by simpa only [mem_ball,dist_zero_right] using hu)).ge

theorem kernel_average (hu : ‖u‖ < 1) (a : ℝ) :
    circleAverage (fun z => kernel u z * a) 0 1 = a := by
  have h : HarmonicOnNhd (fun _ : ℂ => a) (closedBall 0 1) := by
    intro x _
    exact harmonicAt_const a
  exact h.circleAverage_poissonKernel_smul (w:=u)
    (by simpa only [mem_ball,dist_zero_right] using hu)

end
end TasakaFour
