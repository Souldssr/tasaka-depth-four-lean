import BrownAverage

/- Strict negativity is needed only when the product of the eight forms
   is nonzero. The bound here then works pointwise on the unit torus. -/
namespace BrownThree
noncomputable section
open scoped ComplexConjugate

private def amp (u v w : ℂ) :=
  u*v*w + u*v⁻¹*w⁻¹ + u⁻¹*v*w⁻¹ + u⁻¹*v⁻¹*w -
    2 * (u+u⁻¹+v+v⁻¹+w+w⁻¹)

private theorem inv_is_conj {z : ℂ} (hz : ‖z‖ = 1) : z⁻¹ = conj z := by
  apply inv_eq_of_mul_eq_one_right
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  simp

private theorem amp_re {u v w : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    (amp u v w).re = 4*(u.re*v.re*w.re-u.re-v.re-w.re) := by
  unfold amp
  rw [inv_is_conj hu,inv_is_conj hv,inv_is_conj hw]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

private theorem bound1 (a b c : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    0 ≤ 2 + a*b*c-a-b-c := by
  have ab : a*b ≤ 1 := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans (by norm_num)
  have h1 := mul_nonneg (sub_nonneg.mpr (abs_le.mp ha).2) (sub_nonneg.mpr (abs_le.mp hb).2)
  have h2 := mul_nonneg (sub_nonneg.mpr (abs_le.mp hc).2) (sub_nonneg.mpr ab)
  linarith

theorem OnUnit.nz {x : D} (hx : OnUnit x) (i : Fin 4) : x i ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [hx i]; norm_num)

theorem OnUnit.prod {x : D} (hx : OnUnit x) : ‖coordProd x‖ = 1 := by
  simp only [coordProd, norm_mul, hx 0,hx 1,hx 2,hx 3,one_mul]

set_option maxHeartbeats 1000000 in
private theorem quartic_bound {x : D} (hx : OnUnit x) :
    |(quartic x / coordProd x).re| ≤ 8 := by
  let u := x 0*x 1/(x 2*x 3)
  let v := x 0*x 2/(x 1*x 3)
  let w := x 0*x 3/(x 1*x 2)
  have hu : ‖u‖ = 1 := by simp [u,hx 0,hx 1,hx 2,hx 3]
  have hv : ‖v‖ = 1 := by simp [v,hx 0,hx 1,hx 2,hx 3]
  have hw : ‖w‖ = 1 := by simp [w,hx 0,hx 1,hx 2,hx 3]
  have eq : quartic x / coordProd x = amp u v w := by
    have h0 := hx.nz 0
    have h1 := hx.nz 1
    have h2 := hx.nz 2
    have h3 := hx.nz 3
    unfold quartic coordProd amp u v w
    field_simp
    ring
  rw [eq,amp_re hu hv hw]
  have ha := (Complex.abs_re_le_norm u).trans hu.le
  have hb := (Complex.abs_re_le_norm v).trans hv.le
  have hc := (Complex.abs_re_le_norm w).trans hw.le
  have h := bound1 u.re v.re w.re ha hb hc
  have k := bound1 (-u.re) (-v.re) (-w.re)
    (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [abs_neg])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem re_negative {z : ℂ} (hb : |z.re| ≤ 8) (hn : z^2 - 64 ≠ 0) :
    (z^2 - 64).re < 0 := by
  have b : z.re ^ 2 ≤ 64 := by
    obtain ⟨h1,h2⟩ := abs_le.mp hb
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ z.re + 8 by linarith)]
  have hz : (z^2 - 64).re = z.re^2 - z.im^2 - 64 := by
    simp only [sq,Complex.sub_re,Complex.mul_re,Complex.re_ofNat]
  rw [hz]
  by_contra! h
  have hi : z.im = 0 := by nlinarith [sq_nonneg z.im]
  apply hn
  apply Complex.ext
  · rw [hz,Complex.zero_re]
    nlinarith [sq_nonneg z.im]
  · simp [sq,Complex.mul_im,hi]

theorem negative {x : D} (hx : OnUnit x) (h : discr x ≠ 0) :
    (discr x * conj (coordProd x ^ 2)).re < 0 := by
  have ht : coordProd x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx.prod]; norm_num)
  have he : discr x * conj (coordProd x ^ 2) =
      (quartic x / coordProd x)^2 - 64 := by
    rw [← inv_is_conj (show ‖coordProd x^2‖ = 1 by rw [norm_pow,hx.prod,one_pow])]
    unfold discr
    field_simp
  rw [he]
  apply re_negative (quartic_bound hx)
  rw [← he]
  exact mul_ne_zero h (by rw [map_ne_zero_iff _ (starRingEnd ℂ).injective];exact pow_ne_zero _ ht)

end
end BrownThree
