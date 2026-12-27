import FourAvoid

/-! # Evaluate the combination coming from two small letters -/
namespace TasakaFour.Column
noncomputable section
open Finset
variable {n l : ℕ} {w q : Rows n}

def zval (w : Rows n) := values ((Z n).mulVecLin w)
def yval (w : Rows n) := values ((Y n).mulVecLin ((Z n).mulVecLin w))

namespace MinSupport
variable (h : MinSupport l w)
include h

theorem z_first (d r j v : ℕ) (hv : v<l) (e : d+v+r+j=n) :
    zval w d v r j = jump d v (fun x y => values w x y r j) := by
  rw [zval,move_Z _ _ _ _ _ e,h.zero v _ _ _ (by omega)]
  have z (x y a : ℕ) := h.zero v x y a (by omega)
  simp [jump,z]

theorem z_middle (d r j v : ℕ) (hv : v<l) (e : d+r+v+j=n) :
    zval w d r v j = jump d v (fun x y => values w r x y j) := by
  rw [zval,move_Z _ _ _ _ _ e,h.zero r v _ _ (by omega)]
  have z (x y a : ℕ) := h.zero x y v a (by omega)
  have z' (x y a : ℕ) := h.zero x v y a (by omega)
  simp [jump,z,z']

theorem z_last (d r j v : ℕ) (hv : v<l) (e : d+r+j+v=n) :
    zval w d r j v = jump d v (fun x y => values w r j x y) := by
  rw [zval,move_Z _ _ _ _ _ e,h.zero r j v _ (by omega)]
  have z (x y a : ℕ) := h.zero x y a v (by omega)
  simp [jump,z]

theorem z_two (d i j k : ℕ) (lo : (i<l ∧ j<l) ∨ (i<l ∧ k<l) ∨ (j<l ∧ k<l)) :
    zval w d i j k = 0 := by
  by_cases e : d+i+j+k=n
  · by_cases hi : i < l
    · rw [h.z_first d j k i hi e]
      have z (x y : ℕ) := h.zero x y j k (by omega)
      simp [jump,z]
    · rw [h.z_last d i j k (by omega) e]
      have z (x y : ℕ) := h.zero i j x y (by omega)
      simp [jump,z]
  · exact off_weight _ _ _ _ _ e

theorem y_last (d a r v : ℕ) (ha : a<l) (hv : v<l) (e : d+a+r+v=n) :
    yval w d a r v = jump a v (fun i j => zval w d r i j) := by
  rw [yval,move_Y _ _ _ _ _ e]
  change zval w d r v a + jump a r (fun i j => zval w d i j v) + _ = _
  rw [h.z_two _ _ _ _ (by omega)]
  have z : jump a r (fun i j => zval w d i j v) = 0 := by
    apply jump_low
    intro i hi
    rw [h.z_two _ _ _ _ (by omega),h.z_two _ _ _ _ (by omega)]
  rw [z,zero_add,zero_add]
  rfl

theorem y_middle (d a r v : ℕ) (ha : a<l) (hv : v<l) (e : d+a+v+r=n) :
    yval w d a v r = jump a v (fun i j => zval w d i j r) := by
  rw [yval,move_Y _ _ _ _ _ e]
  change zval w d v r a + _ + jump a r (fun i j => zval w d v i j) = _
  rw [h.z_two _ _ _ _ (by omega)]
  have z : jump a r (fun i j => zval w d v i j) = 0 := by
    apply jump_low
    intro i hi
    rw [h.z_two _ _ _ _ (by omega),h.z_two _ _ _ _ (by omega)]
  rw [z,zero_add,add_zero]
  rfl

theorem y_two (d a b c : ℕ) (ha : a<l) (hb : b<l) (hc : c<l) (e : d+a+b+c=n) :
    yval w d a b c = 0 := by
  rw [h.y_last _ _ _ _ ha hc e]
  apply jump_low
  intro i hi
  rw [h.z_two _ _ _ _ (by omega),h.z_two _ _ _ _ (by omega)]

end MinSupport
end
end TasakaFour.Column
