import FourFischer

/-!
# Coefficient bounds for three monomial multiples

For k+l=2m+1 the sign of k-l splits the calculation at k=m.
The estimates are set up to cancel a single centered moment on summing.
-/
namespace TasakaFour.SliceForm
noncomputable section
open Finset

variable {m k l : ℕ}

def ax (x y : ℚ) := (x+1)*(x+2)*(x+3)*(x+4)*(y+1)
def ay (x y : ℚ) := (x+1)*(x+2)*(y+1)*(y+2)*(y+3)
def az (y : ℚ) := (y+1)*(y+2)*(y+3)*(y+4)*(y+5)

theorem ax_pos (k l : ℕ) : 0 < ax k l := by unfold ax; positivity

private theorem left_ax (ht : k+l=2*m+1) (hk : k ≤ m) :
    ax k l ≤ ax m (m+1) := by
  have hh : (k:ℚ)+l=2*m+1 := by exact_mod_cast ht
  have le : (k:ℚ) ≤ m := by exact_mod_cast hk
  have step : ((k:ℚ)+2)*(l+1) ≤ ((m:ℚ)+2)*(m+1+1) := by
    rw [show (l:ℚ)=2*m+1-k by linarith]
    nlinarith [sq_nonneg ((m:ℚ)-k)]
  calc
    _ = ((k:ℚ)+1)*(k+3)*(k+4)*((k+2)*(l+1)) := by unfold ax; ring
    _ ≤ ((m:ℚ)+1)*(m+3)*(m+4)*((m+2)*(m+1+1)) := by gcongr
    _ = _ := by unfold ax; ring

private theorem left_ay (hm : 1 ≤ m) (hk : k ≤ m) (hl : m+1 ≤ l) :
    3^(m+1) * ay k l ≤ 3^l * ax m (m+1) := by
  induction l, hl using Nat.le_induction with
  | base =>
    push_cast
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold ay ax
    have : (k:ℚ) ≤ m := by exact_mod_cast hk
    rw [show (m:ℚ)+1+2=m+3 by ring,show (m:ℚ)+1+3=m+4 by ring]
    calc
      _ ≤ ((m:ℚ)+1)*(m+2)*(m+1+1)*(m+3)*(m+4) := by gcongr
      _ = _ := by ring
  | succ l hl ih =>
    have h : ay k ((l:ℚ)+1) ≤ 3 * ay k l := by
      have hl' : (2:ℚ) ≤ l := by exact_mod_cast (show 2≤l by omega)
      calc
        _ = ((k:ℚ)+1)*(k+2)*(l+2)*(l+3)*(l+4) := by unfold ay; ring
        _ ≤ ((k:ℚ)+1)*(k+2)*(l+2)*(l+3)*(3*(l+1)) := by
          gcongr
          linarith
        _ = _ := by unfold ay; ring
    push_cast
    rw [pow_succ (3:ℚ) l]
    nlinarith only [ih, mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (3:ℚ)^(m+1))]

private theorem left_az (hm : 1 ≤ m) (hl : m+1 ≤ l) :
    3^(m+1) * az l ≤ 7 * (3^l * ax m (m+1)) := by
  induction l, hl using Nat.le_induction with
  | base =>
    push_cast
    rw [mul_left_comm (7:ℚ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hm' : (1:ℚ) ≤ m := by exact_mod_cast hm
    calc
      _ = ((m:ℚ)+2)*(m+3)*(m+4)*((m+5)*(m+6)) := by unfold az; ring
      _ ≤ ((m:ℚ)+2)*(m+3)*(m+4)*(7*((m+1)*(m+2))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
      _ = _ := by unfold ax; ring
  | succ l hl ih =>
    have h : az ((l:ℚ)+1) ≤ 3 * az l := by
      have hl' : (2:ℚ) ≤ l := by exact_mod_cast (show 2≤l by omega)
      calc
        _ = ((l:ℚ)+2)*(l+3)*(l+4)*(l+5)*(l+6) := by unfold az; ring
        _ ≤ ((l:ℚ)+2)*(l+3)*(l+4)*(l+5)*(3*(l+1)) := by
          gcongr
          linarith
        _ = _ := by unfold az; ring
    push_cast
    rw [pow_succ (3:ℚ) l]
    nlinarith only [ih, mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (3:ℚ)^(m+1))]

private theorem growth (d : ℕ) (hd : 1 ≤ d) :
    ((d:ℚ)+1)*(2*d-1) ≤ 3^d := by
  rcases eq_or_lt_of_le hd with h|h
  · subst d; norm_num
  induction d, h using Nat.le_induction with
  | base => norm_num
  | succ d h ih =>
    have : (2:ℚ) ≤ d := by exact_mod_cast (show 2≤d by omega)
    rw [pow_succ]
    push_cast
    specialize ih (by omega)
    nlinarith [sq_nonneg ((d:ℚ)-2)]

private theorem right_ax (ht : k+l=2*m+1) (hk : m < k) :
    (k-(l:ℚ)) * (3^l * ax m (m+1)) ≤ 3^(m+1) * ax k l := by
  let d := k-m
  have hd : 1 ≤ d := by unfold d; omega
  have e : l+d=m+1 := by unfold d; omega
  have ed : (l:ℚ)+d=m+1 := by exact_mod_cast e
  have kt : (k:ℚ)+l=2*m+1 := by exact_mod_cast ht
  have h₁ : ((m:ℚ)+1+1) ≤ (d+1)*(l+1) := by
    nlinarith [show (0:ℚ) ≤ (d:ℚ)*l by positivity]
  have h₂ : ax m (m+1) ≤ (d+1)*ax k l := by
    unfold ax
    rw [mul_left_comm ((d:ℚ)+1)]
    have : (m:ℚ) ≤ k := by exact_mod_cast hk.le
    gcongr
  have h₃ : (0:ℚ) ≤ 2*d-1 := by
    have : (1:ℚ) ≤ d := by exact_mod_cast hd
    linarith
  rw [← e,pow_add,show (k:ℚ)-l=2*d-1 by linarith]
  calc
    _ ≤ (2*(d:ℚ)-1) * (3^l * ((d+1) * ax k l)) := by gcongr
    _ = (3:ℚ)^l * (((d+1)*(2*d-1)) * ax k l) := by ring
    _ ≤ (3:ℚ)^l * (3^d * ax k l) := by
      have := ax_pos k l
      gcongr
      exact growth d hd
    _ = _ := by ring

theorem scalar (hm : 1 ≤ m) (ht : k+l=2*m+1) :
    let p := 3^l * ax m (m+1)
    let t := (3:ℚ)^(m+1)
    2*(3^l * ax k l + (k-(l:ℚ))*p) ≤ 3*t*ax k l ∧
    t*(6*ay k l + az l) + 13*(k-(l:ℚ))*p ≤ 20*t*ax k l := by
  dsimp only
  have h := ax_pos k l
  have hm' := ax_pos m (m+1)
  push_cast at hm'
  have hp : 0 < 3^l * ax m (m+1) := by positivity
  have hx : 0 < 3^(m+1) * ax k l := by positivity
  rcases le_or_gt k m with hk|hk
  · have hl : m+1 ≤ l := by omega
    have le : (k:ℚ)+1 ≤ l := by exact_mod_cast (show k+1≤l by omega)
    have a := mul_le_mul_of_nonneg_left (left_ax ht hk) (by positivity : 0 ≤ (3:ℚ)^l)
    have b := left_ay hm hk hl
    have c := left_az hm hl
    have step := mul_le_mul_of_nonneg_right le hp.le
    constructor <;> linarith only [a,b,c,step,hx]
  · have he : (l:ℚ)+1 ≤ k := by exact_mod_cast (show l+1≤k by omega)
    have hy : ay k l ≤ ax k l := by
      calc
        _ = ((k:ℚ)+1)*(k+2)*(l+2)*(l+3)*(l+1) := by unfold ay; ring
        _ ≤ _ := by unfold ax; gcongr <;> linarith
    have hz : az l ≤ ax k l := by
      calc
        _ = ((l:ℚ)+2)*(l+3)*(l+4)*(l+5)*(l+1) := by unfold az; ring
        _ ≤ _ := by
          unfold ax
          gcongr ?_ * ?_ * ?_ * ?_ * _ <;> linarith
    have a := right_ax ht hk
    have b : 3 * (3:ℚ)^l * ax k l ≤ 3^(m+1) * ax k l := by
      rw [mul_comm (3:ℚ),← pow_succ]
      gcongr <;> norm_num
      omega
    have c := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ (3:ℚ)^(m+1))
    have d := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (3:ℚ)^(m+1))
    constructor <;> linarith only [a,b,c,d,hx]

#print axioms TasakaFour.SliceForm.scalar

end
end TasakaFour.SliceForm
