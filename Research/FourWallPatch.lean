import FourWallJump

/-! Two budgets in the same equation. Only the two reflected
evaluations need the second budget. The principal pair stays signed. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

namespace Wall
open Drift
variable {B H M : ℝ} {m : ℕ}

open Perimeter (rest)
variable {b c d U V : ℝ}

def Lower (f : Tri) (b c d U : ℝ) : Prop :=
  ∀ t x y : ℝ, |t| ≤ c → |x| ≤ c+b → |y| ≤ d+b → ‖f t x y‖ ≤ U

theorem four_lower (z : Lower f b c d U) {t p x : ℝ} (u : 0 ≤ d)
    (ht : |t| ≤ c) (hp : 0 ≤ p) (w : p ≤ b) (hx : 0 ≤ x) (v : x ≤ c) :
    ‖four f t p x d‖ ≤ 4*U := by
  have q := z t (x-p) (d-p) ht (abs_le.mpr (by constructor <;> linarith))
    (abs_le.mpr (by constructor <;> linarith))
  have r := z t (x-p) (-d-p) ht (abs_le.mpr (by constructor <;> linarith))
    (abs_le.mpr (by constructor <;> linarith))
  have s := z t (x+p) (d+p) ht (abs_le.mpr (by constructor <;> linarith))
    (abs_le.mpr (by constructor <;> linarith))
  have e := z t (x+p) (-d+p) ht (abs_le.mpr (by constructor <;> linarith))
    (abs_le.mpr (by constructor <;> linarith))
  push_cast at q r s e
  unfold four
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) e).trans ?_
  refine (add_le_add (add_le_add (norm_add_le _ _) s) le_rfl).trans ?_
  linarith only [q,r]

theorem eight_lower (z : Lower f b c d U) {t p x : ℝ} (u : 0 ≤ d)
    (ht : 0 ≤ t) (y : t ≤ c) (hp : 0 ≤ p) (w : p ≤ b) (hx : 0 ≤ x) (v : x ≤ c) :
    ‖eight f t 0 p x d‖ ≤ 8*t*U := by
  have r := four_lower z u (show |t| ≤ c by rwa [abs_of_nonneg ht]) hp w hx v
  rw [eight,add_zero,sub_zero,← add_mul,← two_mul,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg ht,show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith only [mul_le_mul_of_nonneg_left r ht]

theorem rest_lower (z : Lower f b c d U) {x : ℝ} (a : 0 ≤ b) (l : b ≤ c)
    (u : 0 ≤ d) (hx : 0 ≤ x) (v : x ≤ c) (e : ‖f (b+c) x d‖ ≤ V) :
    ‖rest f b c x d‖ ≤ 4*(b+c)*U + 2*(c-b)*V := by
  have r := four_lower z u
    (show |b-c| ≤ c by rw [abs_of_nonpos (by linarith : b-c ≤ 0)]; linarith)
    (le_refl 0) a hx v
  push_cast at r
  unfold rest
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_mul,← Complex.ofReal_add,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg a (a.trans l)),abs_of_nonpos (sub_nonpos.mpr l),
    show ‖(2:ℂ)‖ = 2 by norm_num]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left r (add_nonneg a (a.trans l)),
    mul_le_mul_of_nonneg_left e (sub_nonneg.mpr l)]

theorem patch (h : Leader f) (z : Lower f b c d U) (a : 0 ≤ b) (l : b ≤ c)
    (u : 0 ≤ d) (rb : ‖f (b+c) b d‖ ≤ V) (rc : ‖f (b+c) c d‖ ≤ V) :
    (c-b)*‖f (b+c) c (-d) - f (b+c) b (-d)‖ ≤ 12*(b+c)*U + 2*(c-b)*V := by
  have q := a.trans l
  have t := le_refl c
  have i := eight_lower z u a l (le_refl 0) a q t
  have j := eight_lower z u q t (le_refl 0) a a l
  rw [Complex.ofReal_zero] at i j
  have e := congrArg norm (Perimeter.pair h b c d)
  rw [norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr l)] at e
  have s := e.le.trans (six _ _ _ _ _ _)
  linarith only [i,j,eight_lower z u a l a le_rfl q t,eight_lower z u q t a le_rfl q t,
    rest_lower z a l u a l rb,rest_lower z a l u q t rc,s]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.patch
end Wall
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
