import BrownPoly

/- Geometry of three points of the unit circle, up to independent signs.
   If x and y are closest modulo sign, x-y is short. It is also close to
   one of z or -z by the rank-two Gram determinant identity. -/
namespace BrownThree
noncomputable section

def corr (x y : ℂ) : ℝ := x.re * y.re + x.im * y.im

theorem corr_comm (x y : ℂ) : corr x y = corr y x := by unfold corr; ring
theorem corr_neg_left (x y : ℂ) : corr (-x) y = -corr x y := by
  simp only [corr,Complex.neg_re,Complex.neg_im]
  ring
theorem corr_neg_right (x y : ℂ) : corr x (-y) = -corr x y := by
  rw [corr_comm,corr_neg_left,corr_comm]
theorem corr_sub (x y z : ℂ) : corr (x-y) z = corr x z - corr y z := by
  simp only [corr,Complex.sub_re,Complex.sub_im]
  ring

theorem diff_sq (x y : ℂ) : ‖x-y‖^2 = ‖x‖^2 + ‖y‖^2 - 2*corr x y := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,corr]
  ring

private theorem gram (x y z : ℂ) :
    ‖x‖^2 * ‖y‖^2 * ‖z‖^2 + 2*corr x y*corr y z*corr x z =
      ‖z‖^2 * corr x y^2 + ‖x‖^2 * corr y z^2 + ‖y‖^2 * corr x z^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,corr]
  ring

private theorem dot_bounds {a b c : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : |b| ≤ a) (hc : |c| ≤ a) (hbc : b ≤ c)
    (hg : 1 + 2*a*b*c = a^2 + b^2 + c^2) :
    1 ≤ 2*a ∧ (1-a)*(1+2*a) ≤ c-b := by
  have bl := (abs_le.mp hb).1
  have bh := (abs_le.mp hb).2
  have cl := (abs_le.mp hc).1
  have ch := (abs_le.mp hc).2
  constructor
  · have t : -(a*a) ≤ b*c := by
      have b1 : |b*c| ≤ a*a := by
        rw [abs_mul]
        exact mul_le_mul hb hc (abs_nonneg _) ha
      exact (abs_le.mp b1).1
    have k : 0 ≤ (2*a-1)*(a+1)^2 := by
      nlinarith only [hg,mul_le_mul_of_nonneg_left t ha,
        mul_nonneg (sub_nonneg.mpr bh) (sub_nonneg.mpr bl),
        mul_nonneg (sub_nonneg.mpr ch) (sub_nonneg.mpr cl)]
    by_contra! h
    exact (not_lt_of_ge k) (mul_neg_of_neg_of_pos (by linarith) (by positivity))
  · have aux : 0 ≤ (a-c)*(a+b) :=
      mul_nonneg (sub_nonneg.mpr ch) (by linarith)
    have k : 0 ≤ (c-b-(1-a)*(1+2*a))*(c-b+1-a) := by
      nlinarith only [hg,mul_nonneg (sub_nonneg.mpr ha') aux]
    rcases ha'.eq_or_lt with e|e
    · subst a
      linarith
    · by_contra! h
      exact (not_lt_of_ge k) (mul_neg_of_neg_of_pos (by linarith) (by linarith))

def Short (x y z : ℂ) : Prop :=
  ‖x-y‖^2 ≤ 1 ∧ ‖x-y-z‖^2 ≤ (1-‖x-y‖^2)^2

theorem short_of_corr {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (ha : 0 ≤ corr x y) (hb : |corr y z| ≤ corr x y) (hc : |corr x z| ≤ corr x y)
    (hbc : corr y z ≤ corr x z) : Short x y z := by
  have h := gram x y z
  simp only [hx,hy,hz,one_pow,mul_one,one_mul] at h
  have s : ‖x-y‖^2 = 2-2*corr x y := by rw [diff_sq,hx,hy]; ring
  have ha' : corr x y ≤ 1 := by linarith [sq_nonneg ‖x-y‖]
  obtain ⟨m,n⟩ := dot_bounds ha ha' hb hc hbc h
  constructor
  · linarith
  · rw [diff_sq (x-y) z,corr_sub,hz,s]
    nlinarith only [n]

end
end BrownThree
