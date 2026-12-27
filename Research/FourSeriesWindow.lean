import FourSeriesEnd
import FourSeriesConvolution

/-! # The extra slice turns all the triangular identities into reflections -/
namespace TasakaFour.Column.Series
noncomputable section
open Finset BrownThree Moments
open TasakaFour.SliceForm (Binary Hom Parity ZeroTrace slide)
variable {s n r k : ℕ} {p : Binary}
open FaceConditions Recovery
variable {F : Triple.Form}

def sample (F : Triple.Form) (s : ℕ) : Slice := fun i j =>
  if i+j≤s then F i j (s-(i+j)) / (scale i * scale j) else 0

def window (g : Slice) (a x : ℕ) :=
  ∑ b ∈ range (a+1), g (a-b) (x+b) * scale (x+b) / scale b

theorem sample_skew (h : TriJac s F) (i j : ℕ) :
    sample F s i j = -sample F s j i := by
  rw [sample,sample,add_comm j i,mul_comm (scale j),h.skew j i]
  split <;> ring

theorem diag_sample (h : TriJac s F) (r : ℕ) : diagonal (sample F s) r = extra F s r := by
  funext x y
  by_cases v : r≤s
  · rw [extra,ite_eq_left v,diagonal,diag,Period.form]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [sample,show r-i+i=r by omega,ite_eq_left v,reflectPair,
      halves_eq (f:=level F (s-r)) (fun a b => h.skew _ _ _),level]
  rw [extra,ite_eq_right v,diagonal]
  apply sum_eq_zero
  intro i hi
  have := mem_range.mp hi
  rw [sample,ite_eq_right (by omega : ¬r-i+i≤s),zero_mul]

theorem window_pos (F : Triple.Form) (a x y : ℕ) (e : a+x+y+1=s) :
    window (sample F s) a (x+1) =
      lowerSum (level F y) (a+1) x / scale (a+1) := by
  rw [window,lowerSum]
  conv_rhs => rw [← sum_range_reflect _ (a+1),sum_div]
  apply sum_congr rfl
  intro b hb
  have u := mem_range.mp hb
  rw [sample,ite_eq_left (by omega : a-b+(x+1+b)≤s),show s-(a-b+(x+1+b))=y by omega,
    show a+1-1-b=a-b by omega,level,show a+1+x-(a-b)=x+1+b by omega,
    mul_div_right_comm (bin (a+1) (a-b)),bin_ratio a b (by omega)]
  have h := scale_ne (x+1+b)
  have := scale_ne (a-b)
  have := scale_ne b
  field_simp

theorem window_axis (h : TriJac s F) (a : ℕ) : window (sample F s) a 0 = 0 := by
  have e : window (sample F s) a 0 = -window (sample F s) a 0 := by
    simp only [window,zero_add,mul_div_cancel_right₀ _ (scale_ne _)]
    conv_lhs => rw [← sum_range_reflect _ (a+1)]
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show a+1-1-i=a-i by omega,show a-(a-i)=i by omega,sample_skew h]
  exact neg_eq_self.mp e.symm

theorem window_end (F : Triple.Form) (a x : ℕ) (e : a+x=s+1) : window (sample F s) a x = 0 := by
  apply sum_eq_zero
  intro b hb
  have := mem_range.mp hb
  rw [sample,ite_eq_right (by omega : ¬a-b+(x+b)≤s),zero_mul,zero_div]

theorem window_symm (h : TriJac s F) (a x y : ℕ) (e : a+x+y=s+1) :
    window (sample F s) a x = window (sample F s) a y := by
  cases x with
  | zero => rw [window_axis h,window_end F _ _ (by omega)]
  | succ x =>
    cases y with
    | zero => rw [window_end F a (x+1) (by omega),window_axis h]
    | succ y =>
      rw [window_pos F a x y (by omega : a+x+y+1=s),window_pos F a y x (by omega),h.move]

#print axioms TasakaFour.Column.Series.diag_sample
#print axioms TasakaFour.Column.Series.window_symm
end
end TasakaFour.Column.Series
