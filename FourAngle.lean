import FourLocal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Units in the projective circle

Angles are in units of π/60. The projective period is 60 and the
ordinary period is 120.
-/
namespace TasakaFour
noncomputable section
open scoped Real

def step : ℝ := π/60
def turn (t : ℝ) : ℂ := Complex.exp ((step*t : ℝ) * Complex.I)
def co (t : ℝ) : ℝ := Real.cos (step*t)

theorem step_pos : 0 < step := by unfold step; positivity
theorem step_mul : step*60 = π := by unfold step; ring

@[simp] theorem turn_norm (t : ℝ) : ‖turn t‖ = 1 := by
  simp [turn,Complex.norm_exp]

theorem turn_disk (t : ℝ) : InDisk (turn t) := (turn_norm t).le

theorem turn_add (a b : ℝ) : turn (a+b) = turn a * turn b := by
  simp only [turn,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem turn_sq (a : ℝ) : turn a ^ 2 = turn (2*a) := by
  rw [sq, two_mul, turn_add]

@[simp] theorem turn_zero : turn 0 = 1 := by simp [turn]

theorem turn_60 : turn 60 = -1 := by
  rw [turn,step_mul,Complex.exp_pi_mul_I]

theorem turn_add_60 (a : ℝ) : turn (a+60) = -turn a := by
  rw [turn_add,turn_60,mul_neg_one]

theorem turn_sub_60 (a : ℝ) : turn (a-60) = -turn a := by
  have h := turn_add_60 (a-60)
  rw [sub_add_cancel] at h
  rw [h,neg_neg]

theorem turn_add_120 (a : ℝ) : turn (a+120) = turn a := by
  rw [show a+120=a+60+60 by ring,turn_add_60,turn_add_60,neg_neg]

theorem turn_re (a : ℝ) : (turn a).re = co a := by simp [turn,co,Complex.exp_re]
theorem turn_im (a : ℝ) : (turn a).im = Real.sin (step*a) := by simp [turn,Complex.exp_im]

theorem co_sub (a b : ℝ) : co (a-b) = BrownThree.corr (turn a) (turn b) := by
  rw [BrownThree.corr,turn_re,turn_re,turn_im,turn_im]
  simp only [co,mul_sub,Real.cos_sub]

theorem co_abs (a : ℝ) : co |a| = co a := by
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,co,co,mul_neg,Real.cos_neg]

theorem co_anti {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 60) (hab : a ≤ b) :
    co b ≤ co a := by
  have h := step_pos
  exact Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg h.le ha)
    ((mul_le_mul_of_nonneg_left hb h.le).trans_eq step_mul) (mul_le_mul_of_nonneg_left hab h.le)

theorem co_20 : co 20 = 1/2 := by
  rw [co,show step*20=π/3 by unfold step; ring, Real.cos_pi_div_three]

theorem turn_diff (a b : ℝ) :
    ‖turn a - turn b‖^2 = 2-2*co (a-b) := by
  rw [BrownThree.diff_sq,turn_norm,turn_norm,co_sub]
  ring

theorem turn_short {a b : ℝ} (h : |a-b| ≤ 20) : InDisk (turn a-turn b) := by
  apply inDisk_of_sq
  have k := co_anti (abs_nonneg _) (by norm_num : (20:ℝ) ≤ 60) h
  rw [co_abs,co_20] at k
  rw [turn_diff]
  linarith

theorem turn_lip (a b : ℝ) : ‖turn a-turn b‖ ≤ step*|a-b| := by
  have e : turn a - turn b = (turn (a-b)-1)*turn b := by
    rw [sub_mul,← turn_add,sub_add_cancel,one_mul]
  rw [e,norm_mul,turn_norm,mul_one,turn,mul_comm _ Complex.I]
  simpa only [Real.norm_eq_abs,abs_mul,abs_of_pos step_pos] using
    Real.norm_exp_I_mul_ofReal_sub_one_le (x:=step*(a-b))

private theorem sin_cos {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 30) :
    1 - Real.cos (step*a) ≤ Real.sin (step*a) := by
  have lo := mul_nonneg step_pos.le ha
  have hi : step*a ≤ π/2 :=
    (mul_le_mul_of_nonneg_left hb step_pos.le).trans_eq (by unfold step; ring)
  have s := Real.sin_nonneg_of_nonneg_of_le_pi lo (by linarith [Real.pi_pos])
  have c := Real.cos_nonneg_of_mem_Icc (x:=step*a) ⟨by linarith [Real.pi_pos],hi⟩
  nlinarith only [s,c,Real.sin_sq_add_cos_sq (step*a),mul_nonneg s c]

theorem turn_between {a b c : ℝ} (h : b ≤ a) (k : c ≤ b)
    (u : a-b ≤ 30) (v : b-c ≤ 30) :
    InDisk (turn a-turn b+turn c) := by
  apply inDisk_of_sq
  have e : ‖turn a-turn b+turn c‖^2 =
      3-2*co (a-b)+2*co (a-c)-2*co (b-c) := by
    rw [← sub_neg_eq_add,BrownThree.diff_sq,turn_diff,norm_neg,turn_norm,
      BrownThree.corr_neg_right,BrownThree.corr_sub,← co_sub,← co_sub]
    ring
  have q := mul_le_mul (sin_cos (sub_nonneg.mpr h) u) (sin_cos (sub_nonneg.mpr k) v)
    (sub_nonneg.mpr (Real.cos_le_one _))
    ((sub_nonneg.mpr (Real.cos_le_one _)).trans (sin_cos (sub_nonneg.mpr h) u))
  rw [e]
  unfold co
  rw [show step*(a-c)=step*(a-b)+step*(b-c) by ring, Real.cos_add]
  linarith only [q]

theorem turn_triangle (a : ℝ) : turn (a+20)-turn a-turn (a+40) = 0 := by
  have h : turn 20 - 1 - turn 40 = 0 := by
    rw [show (40:ℝ) = 20+20 by norm_num,turn_add]
    apply Complex.ext
    · simp only [Complex.sub_re,Complex.mul_re,Complex.one_re,Complex.zero_re,turn_re,
        turn_im,co_20]
      have e := Real.sin_sq_add_cos_sq (step*20)
      rw [show Real.cos (step*20) = 1/2 from co_20] at e
      nlinarith
    · simp only [Complex.sub_im,Complex.mul_im,Complex.one_im,Complex.zero_im,turn_re,
        turn_im,co_20]
      ring
  rw [turn_add,turn_add]
  linear_combination turn a * h

def Window (t a : ℝ) := t ≤ a ∧ a ≤ t+2

private theorem tiny_step {u : ℂ} (h : ‖u‖ ≤ step*2) : Tiny u := by
  have e : step*2 ≤ 21/200 := by unfold step; linarith [Real.pi_lt_d2]
  exact le_trans (pow_le_pow_left₀ (norm_nonneg u) (h.trans e) 2) (by norm_num)

theorem turn_tiny {t a b : ℝ} (ha : Window t a) (hb : Window t b) :
    Tiny (turn a-turn b) := by
  apply tiny_step
  exact (turn_lip _ _).trans (mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩) step_pos.le)

private theorem middle_of_three {t a b c : ℝ} (ha : Window t a)
    (hb : Window t b) (hc : Window t c) :
    ∃ d : ℝ, |a-d| + |b-d| + |c-d| ≤ 2 := by
  obtain ⟨ha,ha'⟩ := ha
  obtain ⟨hb,hb'⟩ := hb
  obtain ⟨hc,hc'⟩ := hc
  rcases le_total a b with h|h <;> rcases le_total b c with i|i <;>
    rcases le_total c a with j|j
  all_goals first | exact ⟨a,by grind [abs_le,abs_eq_max_neg]⟩
                  | exact ⟨b,by grind [abs_le,abs_eq_max_neg]⟩
                  | exact ⟨c,by grind [abs_le,abs_eq_max_neg]⟩

theorem triangle_tiny {t a b c : ℝ} (ha : Window t a) (hb : Window t b) (hc : Window t c) :
    Tiny (turn (b+20)-turn a-turn (c+40)) := by
  obtain ⟨d,hd⟩ := middle_of_three ha hb hc
  apply tiny_step
  have l := turn_lip (b+20) (d+20)
  have r := turn_lip (c+40) (d+40)
  rw [add_sub_add_right_eq_sub] at l r
  have e : turn (b+20)-turn a-turn (c+40) =
      (turn (b+20)-turn (d+20))-(turn a-turn d)-(turn (c+40)-turn (d+40)) := by
    linear_combination turn_triangle d
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  linarith only [l,r,turn_lip a d,mul_le_mul_of_nonneg_left hd step_pos.le]

theorem turn_admissible {t a b c d : ℝ}
    (ha : Window t a) (hb : Window t b) (hc : Window t c) (hd : Window t d) :
    Equations.Admissible (turn a) (turn b) (turn (c+20)) (turn (d+40)) := by
  obtain ⟨ha,ha'⟩ := ha
  obtain ⟨hb,hb'⟩ := hb
  obtain ⟨hc,hc'⟩ := hc
  obtain ⟨hd,hd'⟩ := hd
  have s : -turn (d+40) = turn (d-20) := by
    rw [← turn_sub_60, show d+40-60=d-20 by ring]
  have y (p : ℝ) (l : t ≤ p) (r : p ≤ t+2) (e : c ≤ p) :
      InDisk (turn (c+20)-turn p) :=
    turn_short (abs_le.mpr ⟨by linarith,by linarith⟩)
  have z (p : ℝ) (l : t ≤ p) (r : p ≤ t+2) (e : p ≤ d) :
      InDisk (-turn (d+40)-turn p) := by
    rw [s]
    exact turn_short (abs_le.mpr ⟨by linarith,by linarith⟩)
  by_cases h : d ≤ c
  · exact Or.inl (turn_short (abs_le.mpr ⟨by linarith,by linarith⟩))
  right
  by_cases k : c ≤ a
  · left
    refine ⟨y a ha ha' k,?_⟩
    by_cases j : c ≤ b
    · exact Or.inl (y b hb hb' j)
    right
    have u := (z b hb hb' (by linarith)).rev
    rw [sub_neg_eq_add] at u
    exact ⟨u,turn_between (by linarith) (by linarith) (by linarith) (by linarith)⟩
  · right
    refine ⟨z a ha ha' (by linarith),?_⟩
    by_cases j : b ≤ d
    · exact Or.inl (z b hb hb' j)
    right
    refine ⟨?_,?_⟩
    · rw [← sub_eq_add_neg]
      exact (y b hb hb' (by linarith)).rev
    · rw [s,show turn (d-20)-turn a+turn b = turn b-turn a+turn (d-20) by ring]
      exact turn_between (by linarith) (by linarith) (by linarith) (by linarith)

theorem turn_cluster {t a b c d : ℝ}
    (ha : Window t a) (hb : Window t b) (hc : Window t c) (hd : Window t d) :
    Cluster (turn a) (turn b) (turn (c+20)) (turn (d+40)) :=
  ⟨turn_disk _,turn_disk _,turn_disk _,turn_disk _,turn_tiny ha hb,
   triangle_tiny ha hc hd,triangle_tiny hb hc hd,
   turn_admissible ha hb hc hd,turn_admissible hb ha hc hd⟩

#print axioms TasakaFour.turn_cluster

end
end TasakaFour
