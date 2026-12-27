import FourPole

/-!
# Integrating a piecewise estimate

The estimates are required on the whole of each closed arc. Endpoints
may be shared. The functions themselves can have logarithmic poles.
-/
namespace TasakaFour.Finite
noncomputable section
open Real MeasureTheory Finset Polynomial
open scoped Real

private def cut (m : ℕ) : ℝ := 2*step*m

private theorem cut_mono : Monotone cut := by
  intro a b hab
  have p := step_pos
  unfold cut
  gcongr

private theorem at_cut {t : ℝ} {m : ℕ} (h : t ∈ Set.Icc (cut m) (cut (m+1))) :
    ∃ e, Within e ∧ circleMap 0 1 t = turn (m+e)^2 := by
  let e := t/(2*step)-m
  have p := step_pos
  have eq : 2*step*(m+e) = t := by
    dsimp only [e]
    field_simp
    ring
  have lo := h.1
  have hi := h.2
  unfold cut at lo hi
  push_cast at hi
  refine ⟨e,⟨?_,?_⟩,?_⟩
  · apply (mul_le_mul_iff_right₀ p).mp
    linarith
  · apply (mul_le_mul_iff_right₀ p).mp
    linarith
  · rw [turn_sq,turn,circleMap_zero,Complex.ofReal_one,one_mul,
      show step*(2*(m+e)) = t by linarith]

theorem arc_average {f : ℂ → ℝ} (hf : CircleIntegrable f 0 1) (v : ℕ → ℝ)
    (h : ∀ m : ℕ, m < 60 → ∀ t, Within t → f (turn (m+t)^2) ≤ 60*v m) :
    circleAverage f 0 1 ≤ ∑ m ∈ range 60, v m := by
  have pi := Real.pi_pos
  have p := step_pos
  have z : cut 0 = 0 := by simp [cut]
  have e : cut 60 = 2*π := by norm_num [cut,step]; ring
  let F := fun t => f (circleMap 0 1 t)
  have int (m : ℕ) (hm : m < 60) : IntervalIntegrable F volume (cut m) (cut (m+1)) := by
    apply (show IntervalIntegrable F volume 0 (2*π) from hf).mono_set
    rw [Set.uIcc_of_le (cut_mono (Nat.le_succ m)), Set.uIcc_of_le (by positivity)]
    rw [← z,← e]
    exact Set.Icc_subset_Icc (cut_mono (Nat.zero_le m)) (cut_mono hm)
  have b (m : ℕ) (hm : m ∈ range 60) :
      (∫ t in cut m..cut (m+1), F t) ≤ 2*π*v m := by
    have lt := mem_range.mp hm
    refine (intervalIntegral.integral_mono_on (cut_mono (Nat.le_succ m))
      (int m lt) (g:=fun _ => 60*v m) intervalIntegrable_const ?_).trans_eq ?_
    · intro t ht
      obtain ⟨s,hs,eq⟩ := at_cut ht
      unfold F
      rw [eq]
      exact h m lt s hs
    · rw [intervalIntegral.integral_const,smul_eq_mul]
      unfold cut step
      push_cast
      ring
  have a := sum_le_sum b
  rw [intervalIntegral.sum_integral_adjacent_intervals int,z,e,← mul_sum] at a
  rw [circleAverage_def,smul_eq_mul,inv_mul_le_iff₀ (by positivity)]
  exact a

theorem sumN_cast (f : ℕ → ℕ) (n : ℕ) :
    (sumN f n : ℝ) = ∑ i ∈ range n, (f i : ℝ) := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN,Nat.cast_add,ih,sum_range_succ]

private theorem cap_short {j : ℕ} (hj : j < 60) (hg : dist j ≤ 20)
    (v : ℕ → ℕ) {m : ℕ} (hm : m < 60) (h : v m < cap j v) :
    18 ≤ dist j ∧ 2 < arcDist j m := by
  have c : j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 40 ∨ j = 41 ∨ j = 42 := by
    by_contra! h'
    obtain ⟨a,b,c,d,e,f⟩ := h'
    simp [cap,a,b,c,d,e,f] at h
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl <;> constructor
  all_goals try decide
  all_goals
    norm_num [cap] at h
    by_contra! w
    norm_num [arcDist] at w
    grind

def extra (j : ℕ) (v : ℕ → ℕ) (m : ℕ) :=
  lower j m * (v m - cap j v)
def penalty (j : ℕ) (v : ℕ → ℕ) (m : ℕ) :=
  upper j m * (cap j v - v m)

theorem gain_cast (j : ℕ) (v : ℕ → ℕ) :
    (gain j v:ℝ) = scale*(cap j v : ℝ) + ∑ m ∈ range 60, (extra j v m : ℝ) := by
  rw [gain,Nat.cast_add,Nat.cast_mul,sumN_cast]
  rfl

theorem loss_cast (j : ℕ) (v : ℕ → ℕ) :
    (loss j v:ℝ) = ∑ m ∈ range 60, (penalty j v m : ℝ) := by
  unfold loss
  dsimp only
  split
  · rename_i e
    simp [penalty,beq_iff_eq.mp e]
  · rw [sumN_cast]
    rfl

theorem deviation_bound {j m : ℕ} (hj : j < 60) (hg : dist j ≤ 20) (hm : m < 60)
    (v : ℕ → ℕ) {P : ℝ}
    (l : 60*(lower j m:ℝ) ≤ scale*P)
    (u : 18 ≤ dist j → 2 < arcDist j m → scale*P ≤ 60*(upper j m:ℝ)) :
    60*((extra j v m:ℝ)-penalty j v m) ≤
      scale*P*((v m:ℝ)-cap j v) := by
  unfold extra penalty
  rcases lt_or_ge (v m) (cap j v) with e | e
  · obtain ⟨h,d⟩ := cap_short hj hg v hm e
    rw [Nat.sub_eq_zero_of_le e.le,mul_zero,Nat.cast_zero,Nat.cast_mul,Nat.cast_sub e.le]
    have b : (0:ℝ) ≤ (cap j v:ℝ)-v m := sub_nonneg.mpr (by exact_mod_cast e.le)
    linarith only [mul_le_mul_of_nonneg_right (u h d) b]
  · rw [Nat.sub_eq_zero_of_le e,mul_zero,Nat.cast_zero,Nat.cast_mul,Nat.cast_sub e]
    have b : (0:ℝ) ≤ (v m:ℝ)-cap j v := sub_nonneg.mpr (by exact_mod_cast e)
    linarith only [mul_le_mul_of_nonneg_right l b]

def bonus (j : ℕ) (v : ℕ → ℕ) := (gain j v - loss j v)/scale

theorem kernel_nonneg {u : ℂ} (hu : ‖u‖ < 1) (z : ℂ) (hz : ‖z‖ = 1) :
    0 ≤ kernel u z := by
  rw [kernel,poissonKernel_def,sub_zero,sub_zero,hz]
  exact div_nonneg (by nlinarith [norm_nonneg u]) (sq_nonneg _)

theorem average_compare {p : ℂ[X]} {u : ℂ} (hu : ‖u‖ < 1)
    (hp : p.eval u ≠ 0) (a : ℝ) (v : ℕ → ℝ)
    (h : ∀ m : ℕ, m < 60 → ∀ t : ℝ, Within t →
      let z := turn (m+t)^2
      kernel u z * (Real.log ‖p.eval z‖ - a) ≤ 60*v m) :
    Real.log ‖p.eval u‖ - a ≤ ∑ m ∈ range 60, v m := by
  have hi : CircleIntegrable (fun z => kernel u z * a) 0 1 :=
    (circleIntegrable_const a 0 1).continuousOn_smul (kernel_cont hu)
  have e := arc_average ((logPoly_int hu p).sub hi) v (by
    intro m hm t ht
    simpa only [Pi.sub_apply,logPoly,Pi.smul_apply',smul_eq_mul,Pi.mul_apply,mul_sub]
      using h m hm t ht)
  rw [circleAverage_sub (logPoly_int hu p) hi,kernel_average hu] at e
  exact (sub_le_sub (log_poly_bound hu p hp) le_rfl).trans e

private theorem log_mono_zero {x y : ℝ} (h : x ≤ y) (a : 0 ≤ x) (b : 1 ≤ y) :
    Real.log x ≤ Real.log y := by
  rcases a.eq_or_lt with e|e
  · rw [← e,Real.log_zero]
    exact Real.log_nonneg b
  · exact Real.log_le_log e h

def Boundary (p : ℂ[X]) (T : ℝ) (v : ℕ → ℕ) : Prop := ∀ m : ℕ, m < 60 →
  ∀ t : ℝ, Within t → ‖p.eval (turn (m+t)^2)‖ ≤ T*q^(v m)

private theorem summed_bonus (j : ℕ) (v : ℕ → ℕ) (h : loss j v ≤ gain j v) :
    ((bonus j v:ℝ)-cap j v)*scale ≤
    ∑ m ∈ range 60, ((extra j v m:ℝ)-penalty j v m) := by
  have e := cast_floor (gain j v-loss j v) scale
  rw [Nat.cast_sub h,gain_cast,loss_cast] at e
  rw [sum_sub_distrib,bonus]
  linarith only [e]

private theorem log_estimate {p : ℂ[X]} {u : ℂ} (hu : ‖u‖ < 1) (hp : p.eval u ≠ 0)
    {T : ℝ} (hT : 0 < T) {v : ℕ → ℕ} (hl : ∀ m < 60, 1 ≤ T*q^(v m))
    (hv : Boundary p T v) (j : ℕ)
    (b : ∀ m : ℕ, m < 60 → ∀ t : ℝ, Within t →
      60*((extra j v m:ℝ)-penalty j v m) ≤
        scale*kernel u (turn (m+t)^2)*((v m:ℝ)-cap j v)) :
    ‖p.eval u‖ ≤ T*q^(bonus j v) := by
  have hq := q_pos
  apply (Real.log_le_log_iff (norm_pos_iff.mpr hp) (by positivity)).mp
  have e (m : ℕ) (hm : m < 60) (t : ℝ) (ht : Within t) :
      Real.log ‖p.eval (turn (m+t)^2)‖ ≤ Real.log T + (v m:ℝ)*Real.log q := by
    have a := log_mono_zero (hv m hm t ht) (norm_nonneg _) (hl m hm)
    rw [Real.log_mul hT.ne' (pow_ne_zero _ hq.ne'),Real.log_pow] at a
    exact a
  by_cases h : loss j v ≤ gain j v
  · let d := fun m => ((extra j v m:ℝ)-penalty j v m)*(Real.log q/scale)
    have hq0 := (Real.log_neg hq q_lt).le
    have s := scale_pos
    have g := average_compare hu hp (Real.log T+(cap j v:ℝ)*Real.log q) d (by
      intro m hm t ht
      dsimp only [d]
      have k := kernel_nonneg hu (turn (m+t)^2) (by simp)
      apply (mul_le_mul_iff_right₀ s).mp
      rw [← mul_div_assoc,← mul_div_assoc,mul_div_cancel₀ _ s.ne']
      have i := mul_le_mul_of_nonneg_left (e m hm t ht) (mul_nonneg s.le k)
      linarith only [i,mul_le_mul_of_nonpos_right (b m hm t ht) hq0])
    have z := mul_le_mul_of_nonpos_right (summed_bonus j v h) (div_nonpos_of_nonpos_of_nonneg hq0 s.le)
    rw [mul_assoc, mul_div_cancel₀ _ s.ne',sum_mul] at z
    rw [Real.log_mul hT.ne' (pow_ne_zero _ hq.ne'),Real.log_pow]
    unfold d at g
    linarith only [g,z]
  · have z : bonus j v = 0 := by simp [bonus,Nat.sub_eq_zero_of_le (le_of_not_ge h)]
    rw [z,pow_zero,mul_one]
    have g := average_compare hu hp (Real.log T) (fun _ => 0) (by
      intro m hm t ht
      have h1 := mul_le_of_le_one_right hT.le (q_le (v m))
      have h2 := log_mono_zero ((hv m hm t ht).trans h1) (norm_nonneg _) ((hl _ hm).trans h1)
      exact (mul_nonpos_of_nonneg_of_nonpos (kernel_nonneg hu _ (by simp))
        (sub_nonpos.mpr h2)).trans_eq (by ring))
    simpa only [sum_const_zero,sub_nonpos] using g

def phase (j : ℕ) (a b : ℝ) := a+(delta j+b)+60

private theorem rescaled {p : ℂ[X]} {M : ℝ} (hM : 0 < M)
    {v : ℕ → ℕ} (hv : ∀ m < 60, v m ≤ 4096) (hp : Boundary p M v)
    {j : ℕ} (hj : j < 60) (hg : dist j ≤ 20)
    {a b r : ℝ} (ha : Within a) (hb : Within b) (hr : Radius j r) (hs : r < 1) :
    ‖p.eval (pole r (phase j a b))‖ ≤ M*q^(bonus j v) := by
  let u := pole r (phase j a b)
  have hq := q_pos
  let B := M*q^4096
  have hB : 0 < B := mul_pos hM (pow_pos hq _)
  let P := C (((B⁻¹:ℝ):ℂ)) * p
  have e (z : ℂ) : ‖P.eval z‖ = ‖p.eval z‖/B := by
    unfold P
    rw [eval_mul,eval_C,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hB),div_eq_mul_inv,mul_comm]
  have hu : ‖u‖ < 1 := by rw [show u = pole r (phase j a b) from rfl,pole_norm hr.1]; exact hs
  have h1 (m : ℕ) (hm : m < 60) : 1 ≤ M/B*q^(v m) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hB,one_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le q_lt.le (hv m hm)) hM.le
  have h2 : Boundary P (M/B) v := by
    intro m hm t ht
    rw [e,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hp m hm t ht) hB.le
  have h3 : ‖P.eval u‖ ≤ M/B*q^(bonus j v) := by
    by_cases h : P.eval u = 0
    · rw [h,norm_zero]
      positivity
    exact log_estimate hu h (div_pos hM hB) h1 h2 j (by
      intro m hm t ht
      have k := kernel_bounds hj hg hm ha hb ht hr hs
      exact deviation_bound hj hg hm v k.1 k.2)
  rw [e,div_mul_eq_mul_div] at h3
  exact (div_le_div_iff_of_pos_right hB).mp h3

private theorem min_strict : forallN (fun j => decide (20 < dist j ∨ rmin j < trig)) 60 =
    true := by decide +kernel

private theorem cont_poly (p : ℂ[X]) : Continuous (fun z => p.eval z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq
  | monomial i a =>
    simp only [eval_monomial]
    fun_prop

theorem poly_bound {p : ℂ[X]} {M : ℝ} (hM : 0 < M)
    {v : ℕ → ℕ} (hv : ∀ m < 60, v m ≤ 4096) (hp : Boundary p M v)
    {j : ℕ} (hj : j < 60) (hg : dist j ≤ 20)
    {a b r : ℝ} (ha : Within a) (hb : Within b) (hr : Radius j r) :
    ‖p.eval (pole r (phase j a b))‖ ≤ M*q^(bonus j v) := by
  have h := (hr.le hj hg).trans (q_le _)
  rcases h.eq_or_lt with e|e
  · subst r
    let u := (rmin j:ℝ)/trig
    have t := trig_pos
    have t' : u < 1 := by
      have k : 20 < dist j ∨ rmin j < trig := of_decide_eq_true (forallN_spec min_strict hj)
      rw [show u = (rmin j:ℝ)/trig by rfl,div_lt_iff₀ t,one_mul]
      exact_mod_cast k.resolve_left (not_lt.mpr hg)
    let S := {x : ℝ | ‖p.eval (pole x (phase j a b))‖ ≤ M*q^(bonus j v)}
    have closed : IsClosed S := by
      apply isClosed_le _ continuous_const
      exact ((cont_poly p).comp (show Continuous (fun x => pole x (phase j a b))
        by unfold pole; fun_prop)).norm
    have inc : Set.Ico u 1 ⊆ S := by
      intro s hs
      have a0 : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) t.le
      have g : Radius j s :=
        ⟨a0.trans hs.1,(div_le_iff₀ t).mp hs.1,
          (mul_le_mul_of_nonneg_right hs.2.le t.le).trans hr.2.2⟩
      exact rescaled hM hv hp hj hg ha hb g hs.2
    have eq := closure_minimal inc closed
    rw [closure_Ico t'.ne] at eq
    exact eq ⟨t'.le,le_rfl⟩
  · exact rescaled hM hv hp hj hg ha hb hr e

/-- A Poisson estimate for a function z² p(z²) at the short difference
of two unit numbers. The boundary is covered by 60 closed arcs. -/
theorem short_hit {g : ℂ → ℂ} {M : ℝ} (hM : 0 < M)
    (poly : ∃ p : ℂ[X], ∀ z, g z = z^2 * p.eval (z^2))
    {v : ℕ → ℕ} (hv : ∀ m < 60, v m ≤ 4096)
    (h : ∀ m : ℕ, m < 60 → ∀ t, Within t → ‖g (turn (m+t))‖ ≤ M*q^(v m))
    {j : ℕ} (hj : j < 60) (hg : dist j ≤ 20)
    {a b : ℝ} (ha : Within a) (hb : Within b) (hd : |a-(delta j+b)| ≤ 20) :
    ‖g (turn a-turn (delta j+b))‖ ≤ M*q^(hit j v) := by
  obtain ⟨p,hp⟩ := poly
  have bd : Boundary p M v := by
    intro m hm t ht
    simpa only [hp,norm_mul,norm_pow,turn_norm,one_pow,one_mul] using h m hm t ht
  have hr := radius_of_chord hj hg ha hb hd
  have res := poly_bound hM hv bd hj hg ha hb hr
  rw [hp,norm_mul,norm_pow,chord_square]
  have r := hr.le hj hg
  exact le_trans (mul_le_mul r res (norm_nonneg _) (pow_nonneg q_pos.le _))
    (by rw [hit,pow_add,bonus]; exact le_of_eq (by ring))

#print axioms TasakaFour.Finite.short_hit

end
end TasakaFour.Finite
