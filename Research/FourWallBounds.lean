import FourWallHeight

/-! Keep the two evaluations with equal first coordinate together.
The other four groups and the two remainders obey a common height bound. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

namespace Perimeter
open Drift
variable {B H M : ℝ} {m : ℕ}

def rest (f : Tri) (b c x d : ℂ) :=
  (b+c)*four f (b-c) 0 x d + 2*(b-c)*f (b+c) x d

theorem split (f : Tri) (b c x d : ℂ) :
    eight f b c 0 x d = rest f b c x d + 2*(b-c)*f (b+c) x (-d) := by
  simp only [eight,rest,four,add_zero,sub_zero]
  ring

theorem pair (h : Leader f) (b c d : ℂ) :
    2*(c-b)*(f (b+c) c (-d) - f (b+c) b (-d)) =
    -(eight f b 0 0 c d) - eight f c 0 0 b d + eight f b 0 b c d -
      eight f c 0 b c d - rest f b c b d + rest f b c c d := by
  have a := test_eq f b c d
  rw [h.sum,mul_zero,test,split f b c b d,split f b c c d] at a
  linear_combination a

theorem fit {t x y : ℝ} (a : |t|+x ≤ H) (b : |t|-x ≤ H) (c : |t|+y ≤ H)
    (d : |t|-y ≤ H) (i : |t|+(x-y) ≤ H) (j : |t|-(x-y) ≤ H) :
    height t x y ≤ H := by
  rw [follows]
  have e (x : ℝ) (i : |t|+x ≤ H) (j : |t|-x ≤ H) : |t| + |x| ≤ H := by
    have u : |x| ≤ H - |t| := abs_le.mpr (by constructor <;> linarith)
    linarith
  exact ⟨e x a b,e y c d,e (x-y) i j⟩

set_option maxHeartbeats 1000000 in
theorem four_le (z : Envelope f H B) {t p x b c d : ℝ}
    (a : 0 ≤ b) (l : b ≤ c) (u : 0 ≤ d) (i : 2*c+b ≤ H) (j : 2*c+d ≤ H)
    (ht : |t| ≤ c) (hp : 0 ≤ p) (w : p ≤ b) (hx : 0 ≤ x) (v : x ≤ c) :
    ‖four f t p x d‖ ≤ 4*B := by
  have q := z t (x-p) (d-p) (by apply fit <;> linarith)
  have r := z t (x-p) (-d-p) (by apply fit <;> linarith)
  have s := z t (x+p) (d+p) (by apply fit <;> linarith)
  have e := z t (x+p) (-d+p) (by apply fit <;> linarith)
  push_cast at q r s e
  unfold four
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) e).trans ?_
  refine (add_le_add (add_le_add (norm_add_le _ _) s) le_rfl).trans ?_
  linarith only [q,r]

theorem eight_le (z : Envelope f H B) {t p x b c d : ℝ}
    (a : 0 ≤ b) (l : b ≤ c) (u : 0 ≤ d) (i : 2*c+b ≤ H) (j : 2*c+d ≤ H)
    (ht : 0 ≤ t) (y : t ≤ c) (hp : 0 ≤ p) (w : p ≤ b) (hx : 0 ≤ x) (v : x ≤ c) :
    ‖eight f t 0 p x d‖ ≤ 8*t*B := by
  have r := four_le z a l u i j (show |t| ≤ c by rwa [abs_of_nonneg ht]) hp w hx v
  rw [eight,add_zero,sub_zero,← add_mul,← two_mul,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg ht,show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith only [mul_le_mul_of_nonneg_left r ht]

theorem rest_le (z : Envelope f H B) {x b c d : ℝ}
    (a : 0 ≤ b) (l : b ≤ c) (u : 0 ≤ d) (i : 2*c+b ≤ H) (j : 2*c+d ≤ H)
    (hx : 0 ≤ x) (v : x ≤ c) :
    ‖rest f b c x d‖ ≤ (2*b+6*c)*B := by
  have r := four_le z a l u i j
    (show |b-c| ≤ c by rw [abs_of_nonpos (by linarith : b-c ≤ 0)]; linarith)
    (le_refl 0) a hx v
  have e := z (b+c) x d (by
    apply fit <;> rw [abs_of_nonneg (add_nonneg a (a.trans l))] <;> linarith)
  push_cast at r e
  unfold rest
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_mul,← Complex.ofReal_add,← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg a (a.trans l)),abs_of_nonpos (sub_nonpos.mpr l),
    show ‖(2:ℂ)‖ = 2 by norm_num]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left r (add_nonneg a (a.trans l)),
    mul_le_mul_of_nonneg_left e (sub_nonneg.mpr l)]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Perimeter.pair
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Perimeter.four_le
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Perimeter.eight_le
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Perimeter.rest_le
end Perimeter
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
