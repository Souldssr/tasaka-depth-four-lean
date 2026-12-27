import FourBounds
import FourLog

/-!
# The position of the pole

Write x = exp(i ε π/60), y = exp(i (k+η) π/60) after a common
rotation. Here ε,η ∈ [0,1] and k is the signed gap between the cells.
Then (x-y)² = ‖x-y‖² exp(i (k+ε+η+60) π/60).
-/

namespace TasakaFour
noncomputable section
open scoped ComplexConjugate Real
namespace Finite

def delta (j : ℕ) : ℝ := if j < 30 then j else (j:ℝ)-60

def Within (a : ℝ) := 0 ≤ a ∧ a ≤ 1

theorem delta_abs {j : ℕ} (hj : j < 60) : |delta j| = dist j := by
  unfold delta dist
  split
  · rw [abs_of_nonneg (by positivity),min_eq_left (by omega)]
  · rw [abs_of_nonpos (by have : (j:ℝ) < 60 := by exact_mod_cast hj
                          linarith),min_eq_right (by omega),Nat.cast_sub (by omega)]
    push_cast
    ring

theorem abs_delta_shift {j : ℕ} (hj : j < 60) {a b : ℝ} (ha : Within a) (hb : Within b) :
    ((dist j - 1 : ℕ) : ℝ) ≤ |a - (delta j+b)| ∧
      |a - (delta j+b)| ≤ ((dist j+1:ℕ):ℝ) := by
  have d : |a-b| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩
  rw [show a-(delta j+b) = (a-b)-delta j by ring]
  constructor
  · apply cast_sub_le (abs_nonneg _)
    rw [← delta_abs hj, Nat.cast_one]
    linarith only [d,abs_sub_abs_le_abs_sub (delta j) (a-b),abs_sub_comm (a-b) (delta j)]
  · rw [Nat.cast_add,Nat.cast_one,← delta_abs hj]
    linarith only [d,abs_sub (a-b) (delta j)]

theorem radius_of_chord {j : ℕ} (hj : j < 60) (hg : dist j ≤ 20)
    {a b : ℝ} (ha : Within a) (hb : Within b) (he : |a-(delta j+b)| ≤ 20) :
    Radius j (‖turn a - turn (delta j+b)‖^2) := by
  obtain ⟨l,u⟩ := abs_delta_shift hj ha hb
  have h1 := co_anti (by positivity) (he.trans (by norm_num)) l
  have h2 := co_anti (abs_nonneg _)
    (show ((dist j+1 : ℕ):ℝ) ≤ 60 by exact_mod_cast (show dist j + 1 ≤ 60 by omega)) u
  rw [co_abs] at h1 h2
  have e := (cos_enclosure (k:=dist j - 1) (by omega)).2
  have h := (cos_enclosure (k:=dist j + 1) (by omega)).1
  refine ⟨sq_nonneg _,?_,?_⟩
  · unfold rmin
    apply cast_sub_le (mul_nonneg (sq_nonneg _) trig_pos.le)
    rw [turn_diff]
    push_cast
    linarith only [e, mul_le_mul_of_nonneg_left h1 trig_pos.le]
  · rw [rmax,Nat.cast_min]
    refine le_min (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (turn_short he).sq trig_pos.le) ?_
    refine le_trans ?_ (cast_sub_min _ _)
    rw [turn_diff]
    push_cast
    linarith only [h,mul_le_mul_of_nonneg_left h2 trig_pos.le]

theorem chord_square (a b : ℝ) :
    (turn a-turn b)^2 = (‖turn a-turn b‖^2:ℝ) * turn (a+b+60) := by
  have h (w : ℂ) : ((‖w‖^2:ℝ):ℂ) = w*conj w := by
    rw [Complex.sq_norm,Complex.mul_conj]
  have e (t : ℝ) : turn t * conj (turn t) = 1 := by
    rw [← h,turn_norm]
    norm_num
  rw [h,map_sub,turn_add_60,turn_add]
  linear_combination (turn a-turn b)*turn b * (e a) - (turn a-turn b)*turn a * (e b)

private theorem reduce_arc {j m : ℕ} (hj : j < 60) (hm : m < 60) :
    ∃ d : ℝ, |d| = arcDist j m ∧
      ∀ v : ℝ, co (2*(m:ℝ)-delta j-60+v) = co (d+v) := by
  let n := 2*m + (if j < 30 then 120 else 180) - j
  have e : (n:ℝ) = 2*(m:ℝ)-delta j+120 := by
    unfold n delta
    split <;> rw [Nat.cast_sub (by omega)] <;> push_cast <;> ring
  refine ⟨((n % 120 : ℕ) : ℝ)-60,?_,?_⟩
  · change _ = (((n%120-60)+(60-n%120) : ℕ):ℝ)
    by_cases h : 60 ≤ n%120
    · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
      norm_num
    · rw [Nat.sub_eq_zero_of_le (by omega),zero_add,Nat.cast_sub (by omega),
        abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast (show n%120 ≤ 60 by omega)))]
      push_cast
      ring
  · intro v
    have per (a : ℝ) : co (a+120) = co a := by rw [← turn_re,turn_add_120,turn_re]
    have hn : n < 360 := by unfold n; split <;> omega
    have ht : n/120 = 0 ∨ n/120 = 1 ∨ n/120 = 2 := by omega
    rcases ht with h | h | h
    · have t : n%120 = n := by omega
      rw [t,e,show 2*(m:ℝ)-delta j+120-60+v = 2*(m:ℝ)-delta j-60+v+120 by ring,per]
    · have t : n%120+120=n := by omega
      have r : (((n%120:ℕ):ℝ)+120) = (n:ℝ) := by exact_mod_cast t
      rw [show 2*(m:ℝ)-delta j-60+v=((n%120:ℕ):ℝ)-60+v by linarith]
    · have t : n%120+240=n := by omega
      have r : (((n%120:ℕ):ℝ)+240) = (n:ℝ) := by exact_mod_cast t
      rw [show 2*(m:ℝ)-delta j-60+v=((n%120:ℕ):ℝ)-60+v+120 by linarith,per]

private theorem perturb {k : ℕ} (hk : k ≤ 60) {x y : ℝ} (hx : |x| = k) (hy : |y| ≤ 2) :
    co (min 60 (k+2) : ℕ) ≤ co (x+y) ∧ co (x+y) ≤ co (k-2 : ℕ) := by
  have hk' : (k:ℝ) ≤ 60 := by exact_mod_cast hk
  have hl : ((k-2:ℕ):ℝ) ≤ |x+y| := by
    apply cast_sub_le (abs_nonneg _)
    have a := abs_add_le (x+y) (-y)
    rw [add_neg_cancel_right,abs_neg,hx] at a
    push_cast
    linarith
  have hu : |x+y| ≤ (k:ℝ)+2 := by linarith [abs_add_le x y]
  rw [← co_abs (x+y), Nat.cast_min, Nat.cast_add]
  norm_num only [Nat.cast_ofNat]
  by_cases h : |x+y| ≤ 60
  · exact ⟨co_anti (abs_nonneg _) (min_le_left _ _) (le_min h hu),
      co_anti (by positivity) h hl⟩
  · have s : co |x+y| = co (120-|x+y|) := by
      have t := turn_add_120 (-|x+y|)
      rw [show 120-|x+y|= -|x+y|+120 by ring,← turn_re (-|x+y|+120),t,turn_re,co,co,mul_neg,Real.cos_neg]
    rw [s]
    have hp : 0 ≤ 120-|x+y| := by linarith
    have ht : 120-|x+y| ≤ 60 := by linarith
    refine ⟨co_anti hp (min_le_left _ _) (le_min ht (by linarith)),
      co_anti (by positivity) ht ?_⟩
    apply cast_sub_le hp
    push_cast
    linarith

theorem arc_enclosure {j m : ℕ} (hj : j < 60) (hm : m < 60)
    {a b e : ℝ} (ha : Within a) (hb : Within b) (he : Within e) :
    let v := co (2*(m+e)-(a+(delta j+b)+60))
    (angleL j m:ℝ) ≤ trig*(1+v) ∧ (trig:ℝ)*(1+v) ≤ angleH j m := by
  obtain ⟨x,hx,h⟩ := reduce_arc hj hm
  have hv : |2*e-a-b| ≤ 2 := abs_le.mpr
    ⟨by linarith [ha.2,hb.2,he.1],by linarith [ha.1,hb.1,he.2]⟩
  have hk : arcDist j m ≤ 60 := by unfold arcDist; dsimp; omega
  obtain ⟨l,u⟩ := perturb hk hx hv
  dsimp only
  rw [show 2*(m+e)-(a+(delta j+b)+60)=2*(m:ℝ)-delta j-60+(2*e-a-b) by ring,h]
  exact ⟨(cos_enclosure (k:=min 60 (arcDist j m+2)) (by omega)).1.trans
      (mul_le_mul_of_nonneg_left (by linarith only [l]) trig_pos.le),
    le_trans (mul_le_mul_of_nonneg_left (by linarith only [u]) trig_pos.le)
      (cos_enclosure (k:=arcDist j m-2) (by omega)).2⟩

def pole (r a : ℝ) := (r:ℂ) * turn a

theorem pole_norm {r : ℝ} (h : 0 ≤ r) (a : ℝ) : ‖pole r a‖ = r := by
  rw [pole,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h,turn_norm,mul_one]

theorem kernel_eq {r : ℝ} (hr : 0 ≤ r) (a b : ℝ) :
    kernel (pole r a) (turn b) = (1-r^2)/(1+r^2-2*r*co (b-a)) := by
  have t : BrownThree.corr (turn b) (pole r a) = r*co (b-a) := by
    rw [co_sub,pole,BrownThree.corr,BrownThree.corr]
    simp only [Complex.re_ofReal_mul,Complex.im_ofReal_mul]
    ring
  rw [kernel,poissonKernel_def,sub_zero,sub_zero,BrownThree.diff_sq,t,turn_norm,pole_norm hr]
  ring

theorem kernel_den {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (a : ℝ) :
    0 < 1+r^2-2*r*co a := by
  have h : co a ≤ 1 := Real.cos_le_one _
  linarith only [mul_le_mul_of_nonneg_left h hr,sq_pos_of_pos (sub_pos.mpr hr')]

theorem kernel_bounds {j m : ℕ} (hj : j < 60) (hg : dist j ≤ 20) (hm : m < 60)
    {a b e r : ℝ} (ha : Within a) (hb : Within b) (he : Within e)
    (hr : Radius j r) (hr' : r < 1) :
    let P := kernel (pole r (a+(delta j+b)+60)) (turn (m+e)^2)
    60*(lower j m:ℝ) ≤ scale*P ∧
    (18 ≤ dist j → 2 < arcDist j m → scale*P ≤ 60*(upper j m:ℝ)) := by
  dsimp only
  rw [turn_sq,kernel_eq hr.1]
  have e := arc_enclosure hj hm ha hb he
  exact ⟨minor_bound hj hg hm hr e.1 (kernel_den hr.1 hr' _),
    fun l t => major_bound hj hg hm l t hr e.2 (kernel_den hr.1 hr' _)⟩

end Finite
end
end TasakaFour
