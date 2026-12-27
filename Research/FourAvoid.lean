import FourMoveColumn
import FourBrownColumn

/-! # The transposed Brown product on a column avoiding the first letters -/
namespace TasakaFour.Column
noncomputable section
open Finset
variable {n l : ℕ} {w q : Rows n}

theorem allBrackets_values (q : Rows n) (a b c d : ℕ) :
    values (allBrackets n q) a b c d = bracket (values q) a b c d := by
  by_cases ht : a+b+c+d=n
  · rw [values,dite_eq_left ht]
    rfl
  have z : bracket (values q) a b c d = 0 := by
    by_contra ne
    exact ht (bracket_bound (unbounded_box q) _ _ _ _ ne).1
  rw [values,dite_eq_right ht,z]

def MinSupport (l : ℕ) (q : Rows n) : Prop :=
  ∀ i j k a, values q i j k a ≠ 0 → l ≤ i ∧ l ≤ j ∧ l ≤ k ∧ l ≤ a

theorem MinSupport.zero (h : MinSupport l w) (a b c d : ℕ)
    (lo : a<l ∨ b<l ∨ c<l ∨ d<l) : values w a b c d = 0 := by
  by_contra ne
  have := h a b c d ne
  omega

theorem jump_low (a b : ℕ) (g : Slice)
    (h : ∀ i, i < a → g (a+b-i) i = g i (a+b-i)) : jump a b g = 0 := by
  unfold jump
  apply sum_eq_zero
  intro i hi
  rw [h i (mem_range.mp hi),sub_self,mul_zero]

theorem off_weight (w : Rows n) (a b c d : ℕ) (ht : a+b+c+d ≠ n) :
    values w a b c d = 0 := by simp only [values,dite_eq_right ht]

theorem MinSupport.brown_low (h : MinSupport l w) (a b c d : ℕ) (ha : a < l) :
    values (brownColumn n w) a b c d = 0 := by
  have z (i j k : ℕ) : values ((Z n).mulVecLin w) a i j k = 0 := by
    by_cases e : a+i+j+k=n
    · rw [move_Z _ _ _ _ _ e,h.zero i j k a (by omega)]
      rw [jump_low a i (fun x y => values w x y j k) (fun _ hi => by rw [h.zero _ _ _ _ (by omega),h.zero _ _ _ _ (by omega)]),
        jump_low a j (fun x y => values w i x y k) (fun _ hj => by rw [h.zero _ _ _ _ (by omega),h.zero _ _ _ _ (by omega)]),
        jump_low a k (fun x y => values w i j x y) (fun _ hk => by rw [h.zero _ _ _ _ (by omega),h.zero _ _ _ _ (by omega)])]
      simp
    · exact off_weight _ _ _ _ _ e
  have y (i j k : ℕ) :
      values ((Y n).mulVecLin ((Z n).mulVecLin w)) a i j k = 0 := by
    by_cases e : a+i+j+k=n
    · rw [move_Y _ _ _ _ _ e]
      simp only [z,jump,sub_self,mul_zero,sum_const_zero,add_zero]
    · exact off_weight _ _ _ _ _ e
  by_cases e : a+b+c+d=n
  · simp only [brownColumn,LinearMap.comp_apply]
    rw [move_X _ _ _ _ _ e]
    simp only [y,jump,sub_self,mul_zero,sum_const_zero,add_zero]
  · exact off_weight _ _ _ _ _ e

theorem small_brown {q : Rows n} (hq : Vanishes (Z n) q)
    (h : MinSupport l (allBrackets n q)) {a b c : ℕ} (ha : a < l) (hb : b < l) (hc : c < l)
    (d : ℕ) : values (brownColumn n (allBrackets n q)) d a b c = 0 := by
  have e := (allBrackets_zero _).mp (brown_bracket_zero hq) d a b c
  unfold bracket frontComm backComm at e
  simpa only [(fun i j k => h.brown_low a i j k ha),(fun i j k => h.brown_low b i j k hb),(fun i j k => h.brown_low c i j k hc),
    sub_zero,add_zero,sub_self] using e

#print axioms TasakaFour.Column.small_brown
end
end TasakaFour.Column
