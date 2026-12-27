import FourJointCube

/-! The coupled identities contract four distinct directions relative
to the same maximum. All terms on the right of the last identity have
height at most four, while its left side has height five. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

namespace Network
variable {k : ℕ} (p : Grade k g) (h : Residue g)
include p

open Drift
include h

theorem atFour {B : ℝ} (q : BoxBound g 3 B) :
    ‖g 2 4 (-1)‖ ≤ 2*B ∧ ‖g 3 4 (-1)‖ ≤ 2*B ∧ ‖g 4 3 (-2)‖ ≤ 2*B := by
  have a := q 1 3 (-2) (by norm_num) (by norm_num) (by norm_num)
  have b := q 2 3 (-1) (by norm_num) (by norm_num) (by norm_num)
  push_cast at a b
  have nb := (norm_nonneg _).trans a
  have v := (congrArg norm (eq_sub_of_add_eq h.sample_eq)).le.trans (norm_sub_le _ _)
  have t := congrArg norm (eq_neg_of_add_eq_zero_left (reverse p h))
  have s := (congrArg norm (third p h)).le.trans (norm_sub_le _ _)
  simp only [norm_mul,norm_neg] at v t s
  norm_num at a b v t s
  constructor
  · linarith only [a,b,v,nb]
  constructor
  · linarith only [a,t,nb]
  linarith only [a,b,s,nb]

theorem atFive {B : ℝ} (q : BoxBound g 4 B) : ‖g 2 5 (-1)‖ ≤ 2*B := by
  have a := q 1 3 (-2) (by norm_num) (by norm_num) (by norm_num)
  have b := q 2 3 (-1) (by norm_num) (by norm_num) (by norm_num)
  have c := q 1 4 (-2) (by norm_num) (by norm_num) (by norm_num)
  have d := q 3 4 (-2) (by norm_num) (by norm_num) (by norm_num)
  have E (a b c d : ℂ) : ‖a+b-c-d‖ ≤ ‖a‖+‖b‖+‖c‖+‖d‖ := by
    linarith only [norm_add_le a b,norm_sub_le (a+b) c,norm_sub_le (a+b-c) d]
  have t := (congrArg norm (fourth p h)).le.trans (E _ _ _ _)
  simp only [norm_mul] at t
  norm_num at a b c d t
  have nb := (norm_nonneg _).trans a
  linarith only [a,b,c,d,t,nb]

omit h in
theorem divide_height (R t x y : ℝ) (pos : 0 < R) :
    ‖g (t/R:ℝ) (x/R:ℝ) (y/R:ℝ)‖ = ‖g t x y‖ / R^(2*k) := by
  have w (r : ℝ) : (R:ℂ) * ((r/R:ℝ):ℂ) = r := by
    rw [← Complex.ofReal_mul,mul_div_cancel₀ _ pos.ne']
  have v := congrArg norm (p.scale (R:ℂ) (t/R:ℝ) (x/R:ℝ) (y/R:ℝ))
  rw [w,w,w,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos] at v
  rw [v,mul_comm,mul_div_cancel_right₀ _ (by positivity)]

def JointSmall (g : Tri) (M : ℝ) : Prop :=
  ‖g (1/2) 1 (-(1/4))‖ < M/1000 ∧ ‖g (3/4) 1 (-(1/4))‖ < M/1000 ∧
  ‖g 1 (3/4) (-(1/2))‖ < M/1000 ∧ ‖g (2/5) 1 (-(1/5))‖ < M/1000

theorem simultaneous (l : 18 ≤ k) {M : ℝ} (z : Maximum g M) : JointSmall g M := by
  have s : Scale (2*k) g := p.scale
  have i := atFour p h (shrink s z.2.1 (by norm_num : (0:ℝ) < 3))
  have j := atFive p h (shrink s z.2.1 (by norm_num : (0:ℝ) < 4))
  have u (R T t x y : ℝ) (rp : 0 < R) (tp : 0 < T) (rt : R/T ≤ 4/5)
      (v : ‖g t x y‖ ≤ 2*(R^(2*k)*M)) :
      ‖g (t/T:ℝ) (x/T:ℝ) (y/T:ℝ)‖ < M / 1000 := by
    have a : (R/T)^(2*k) ≤ (4/5:ℝ)^36 :=
      (pow_le_pow_left₀ (by positivity) rt _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    rw [divide_height p _ _ _ _ tp]
    apply lt_of_le_of_lt (div_le_div_of_nonneg_right v (by positivity))
    rw [show 2*(R^(2*k)*M)/T^(2*k) = 2*((R/T)^(2*k)*M) by rw [div_pow]; ring]
    linarith only [mul_le_mul_of_nonneg_right a z.1.le,z.1]
  have a := u 3 4 2 4 (-1) (by norm_num) (by norm_num) (by norm_num) (by push_cast; exact i.1)
  have b := u 3 4 3 4 (-1) (by norm_num) (by norm_num) (by norm_num) (by push_cast; exact i.2.1)
  have c := u 3 4 4 3 (-2) (by norm_num) (by norm_num) (by norm_num) (by push_cast; exact i.2.2)
  have d := u 4 5 2 5 (-1) (by norm_num) (by norm_num) (by norm_num) (by push_cast; exact j)
  unfold JointSmall
  norm_num at a b c d ⊢
  exact ⟨a,b,c,d⟩

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Network.simultaneous
end Network
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
