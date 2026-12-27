import FourTrig

/-! # From the finite quadratic tests to real inequalities -/
namespace TasakaFour.Finite
noncomputable section

theorem trig_pos : (0 : ℝ) < trig := by norm_num [trig]
theorem scale_pos : (0 : ℝ) < scale := by norm_num [scale]

def quadratic (p c x : ℝ) :=
  p*((trig:ℝ)+x)^2 + scale*x^2 - (2*p*x*c + scale*(trig:ℝ)^2)

private theorem qdiff (p c x y : ℝ) :
    quadratic p c y - quadratic p c x =
    2*(y-x)*((p+scale)*x+p*trig-p*c)+(p+scale)*(y-x)^2 := by
  unfold quadratic
  ring

private theorem qdiff_le {p c x y : ℝ} (hp : 0 ≤ p)
    (hs : 0 ≤ (y-x)*((p+scale)*x+p*trig-p*c)) :
    quadratic p c x ≤ quadratic p c y := by
  have hh := scale_pos
  linarith only [qdiff p c x y,hs,mul_nonneg (add_nonneg hp hh.le) (sq_nonneg (y-x))]

private theorem qmin {p c l u : ℕ} (t : minorTest p c l u = true)
    {x : ℝ} (hl : l ≤ x) (hu : x ≤ u) :
    quadratic p c x ≤ 0 := by
  simp only [minorTest,Bool.and_eq_true,decide_eq_true_eq] at t
  unfold left right at t
  have e : quadratic p c l ≤ 0 := by
    rw [quadratic,sub_nonpos]
    exact_mod_cast t.1
  have f : quadratic p c u ≤ 0 := by
    rw [quadratic,sub_nonpos]
    exact_mod_cast t.2
  rcases le_total (((p:ℝ)+scale)*x+p*trig-p*c) 0 with h|h
  · exact le_trans (qdiff_le (by positivity) (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr hl) h)) e
  · exact le_trans (qdiff_le (by positivity) (mul_nonneg (sub_nonneg.mpr hu) h)) f

private theorem qmax {p c l u : ℕ} (t : majorTest p c l u = true)
    {x : ℝ} (hl : l ≤ x) (hu : x ≤ u) :
    0 ≤ quadratic p c x := by
  simp only [majorTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at t
  unfold left right at t
  rcases t with (⟨a,b⟩ | ⟨a,b⟩) | a
  · have e : 0 ≤ quadratic p c l := by
      rw [quadratic,sub_nonneg]
      exact_mod_cast b
    have f : 0 ≤ ((p:ℝ)+scale)*l+p*trig-p*c := by
      rw [sub_nonneg]
      exact_mod_cast a
    exact e.trans (qdiff_le (by positivity) (mul_nonneg (sub_nonneg.mpr hl) f))
  · have e : 0 ≤ quadratic p c u := by
      rw [quadratic,sub_nonneg]
      exact_mod_cast b
    have f : ((p:ℝ)+scale)*u+p*trig-p*c ≤ 0 := by
      rw [sub_nonpos]
      exact_mod_cast a
    exact e.trans (qdiff_le (by positivity) (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr hu) f))
  · have e : (scale:ℝ)^2*trig^2+(p:ℝ)^2*c^2 ≤ 2*(p:ℝ)^2*c*trig := by exact_mod_cast a
    have hp := scale_pos
    apply nonneg_of_mul_nonneg_left _ (show 0 < (p:ℝ)+scale by positivity)
    rw [quadratic]
    linarith only [sq_nonneg (((p:ℝ)+scale)*x+p*trig-p*c),e]

def q : ℝ := 127/128

theorem q_pos : 0 < q := by norm_num [q]
theorem q_lt : q < 1 := by norm_num [q]
theorem q_le (n : ℕ) : q^n ≤ 1 := pow_le_one₀ q_pos.le q_lt.le

theorem test_entry {j : ℕ} (hj : j < 60) (hg : dist j ≤ 20) :
    rmax j * 128^(radiusExponent j) ≤ trig*127^(radiusExponent j) ∧
    forallN (kernelTest j) 60 = true := by
  have e := forallN_spec kernel_checked hj
  simpa only [poleTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    not_lt.mpr hg, false_or] using e

theorem radius_le {j : ℕ} (hj : j < 60) (hg : dist j ≤ 20) {r : ℝ}
    (hr : r*trig ≤ rmax j) : r ≤ q^(radiusExponent j) := by
  have h := (test_entry hj hg).1
  have a : (rmax j:ℝ) * 128^(radiusExponent j) ≤ (trig:ℝ)*127^(radiusExponent j) := by
    exact_mod_cast h
  rw [q,div_pow,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_right₀ trig_pos).mp
  linarith only [a,mul_le_mul_of_nonneg_right hr (show 0 ≤ (128:ℝ)^(radiusExponent j) by positivity)]

theorem arcTest {j m : ℕ} (hj : j < 60) (hg : dist j ≤ 20) (hm : m < 60) :
    minorTest (60*lower j m) (angleL j m) (rmin j) (rmax j) = true ∧
    (dist j < 18 ∨ arcDist j m ≤ 2 ∨
      majorTest (60*upper j m) (angleH j m) (rmin j) (rmax j) = true) := by
  have e := forallN_spec (test_entry hj hg).2 hm
  simpa only [kernelTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,or_assoc] using e

/-- A bound on the scaled radius for a pair of cells. -/
def Radius (j : ℕ) (r : ℝ) : Prop :=
  0 ≤ r ∧ (rmin j : ℝ) ≤ r*trig ∧ r*trig ≤ rmax j

theorem Radius.le {j : ℕ} {r : ℝ} (hr : Radius j r) (hj : j < 60) (hg : dist j ≤ 20) :
    r ≤ q^(radiusExponent j) := radius_le hj hg hr.2.2

private theorem qmono {p x a b : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) (h : a ≤ b) :
    quadratic p b x ≤ quadratic p a x := by
  unfold quadratic
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*p*x by positivity)]

private theorem qform (p r v : ℝ) :
    quadratic p ((trig : ℝ)*(1+v)) (r*trig) =
      (p*(1+r^2-2*r*v)-scale*(1-r^2))*(trig:ℝ)^2 := by
  unfold quadratic
  ring

theorem minor_bound {j m : ℕ} (hj : j < 60) (hg : dist j ≤ 20) (hm : m < 60)
    {r v : ℝ} (hr : Radius j r)
    (hv : (angleL j m:ℝ) ≤ trig*(1+v)) (hd : 0 < 1+r^2-2*r*v) :
    60*(lower j m : ℝ) ≤ scale*((1-r^2)/(1+r^2-2*r*v)) := by
  have e := qmin (arcTest hj hg hm).1 hr.2.1 hr.2.2
  have t := le_trans (qmono (by positivity) (mul_nonneg hr.1 trig_pos.le) hv) e
  rw [qform,Nat.cast_mul,Nat.cast_ofNat] at t
  rw [← mul_div_assoc,le_div_iff₀ hd,← sub_nonpos]
  exact nonpos_of_mul_nonpos_left t (pow_pos trig_pos 2)

theorem major_bound {j m : ℕ} (hj : j < 60) (hg : dist j ≤ 20) (hm : m < 60)
    (ha : 18 ≤ dist j) (hb : 2 < arcDist j m)
    {r v : ℝ} (hr : Radius j r)
    (hv : (trig:ℝ)*(1+v) ≤ angleH j m) (hd : 0 < 1+r^2-2*r*v) :
    (scale:ℝ)*((1-r^2)/(1+r^2-2*r*v)) ≤ 60*(upper j m : ℝ) := by
  have u := ((arcTest hj hg hm).2.resolve_left (not_lt.mpr ha)).resolve_left (not_le.mpr hb)
  have e := qmax u hr.2.1 hr.2.2
  have t := le_trans e (qmono (by positivity) (mul_nonneg hr.1 trig_pos.le) hv)
  rw [qform,Nat.cast_mul,Nat.cast_ofNat] at t
  rw [← mul_div_assoc,div_le_iff₀ hd,← sub_nonneg]
  exact nonneg_of_mul_nonneg_left t (pow_pos trig_pos 2)

end
end TasakaFour.Finite
