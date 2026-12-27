import BrownMaximum

/- At a maximum, one period expansion gives 1 ≤ 2s. A second expansion
   gives 1 ≤ 2(1+s)(1-s)² ≤ 3/4. Here s = ‖x-y‖². -/
namespace BrownThree
noncomputable section
variable {f : Tri} {n : ℕ}

def PeriodStep (f : Tri) : Prop :=
  ∀ x y z, f x y z = f (x-y) y z + f x (x-y) z

private theorem collapse {M s t : ℝ} (hM : 0 ≤ M) (hs : s ≤ 1)
    (ht : t ≤ (1-s)^2) (h1 : M ≤ s*M+s*M)
    (h2 : M ≤ t*s*M+t*M+(t*M+s*t*M)) : M = 0 := by
  by_contra hn
  have hp := lt_of_le_of_ne hM (Ne.symm hn)
  have a : 1 ≤ 2*s := (mul_le_mul_iff_of_pos_right hp).mp (by linarith)
  have b : 1 ≤ 2*(1+s)*t :=
    (mul_le_mul_iff_of_pos_right hp).mp (by linarith)
  have c : 2*(1+s)*t ≤ 2*(1-s)*(1-s^2) := by
    nlinarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 1+s by linarith)]
  have d := mul_le_mul_of_nonneg_right (show 1-s^2 ≤ 3/4 by nlinarith)
    (show 0 ≤ 2*(1-s) by linarith)
  linarith

theorem short_peak {x y z : ℂ} (cyc : ∀ a b c, f a b c = f c a b)
    (step : PeriodStep f) (h : Unit3 x y z) (hd : Short x y z)
    (hm : Major f ‖f x y z‖) : ‖f x y z‖ = 0 := by
  obtain ⟨hx,hy,hz⟩ := h
  let u := x-y
  have s : ‖u‖^2 ≤ 1 := hd.1
  have hu : ‖u‖ ≤ 1 := le_of_sq_le_sq (by simpa using s) zero_le_one
  have hv : ‖u-z‖ ≤ 1 := by
    have h2 : ‖u-z‖^2 ≤ (1-‖u‖^2)^2 := hd.2
    have hl := le_of_sq_le_sq h2 (sub_nonneg.mpr s)
    linarith [sq_nonneg ‖u‖]
  have hv' : ‖z-u‖ ≤ 1 := by rwa [norm_sub_rev]
  have t : ‖f x y z‖ ≤ ‖f u y z‖ + ‖f x u z‖ :=
    (congrArg norm (step x y z)).le.trans (norm_add_le _ _)
  apply collapse (norm_nonneg _) s hd.2
  · have a := hm u y z hu hy.le hz.le
    have b := hm x u z hx.le hu hz.le
    simp only [hx,hy,hz,one_pow,one_mul,mul_one] at a b
    exact t.trans (add_le_add a b)
  · have a := hm (z-u) u y hv' hu hy.le
    have b := hm z (z-u) y hz.le hv' hy.le
    have c := hm (u-z) z x hv hz.le hx.le
    have d := hm u (u-z) x hu hv hx.le
    simp only [hx,hy,hz,norm_sub_rev z u,one_pow,one_mul,mul_one] at a b c d
    rw [cyc u y z,← cyc u z x,step z u y,step u z x] at t
    exact t.trans (add_le_add ((norm_add_le _ _).trans (add_le_add a b))
      ((norm_add_le _ _).trans (add_le_add c d)))

theorem periodic_tensor_zero (r : Coeff n)
    (cyc : ∀ a b c, encode n r a b c = encode n r c a b)
    (step : PeriodStep (encode n r)) : r = 0 := by
  have hx : ∀ a b c, encode n r (-a) b c = encode n r a b c := by
    intro a b c
    simp only [encode,combine_eval,mon,powE_neg]
  have hz : ∀ a b c, encode n r a b (-c) = encode n r a b c := by
    intro a b c
    simp only [encode,combine_eval,mon,powE_neg]
  obtain ⟨x,y,z,h,hm⟩ := encode_peak r
  obtain ⟨a,b,c,hu,hd,he⟩ := arrange cyc hx hz h
  rw [← he] at hm
  have e := short_peak cyc step hu hd hm
  rw [e] at hm
  exact encode_zero_of_major hm

end
end BrownThree
