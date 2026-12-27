import FourSeriesChain
import FourSeriesDiag

/-! # All slices of a triangular Jacobi functional give a chain -/
namespace TasakaFour.Column.Series
noncomputable section
open Finset BrownThree Moments
open TasakaFour.SliceForm (Binary Hom Parity ZeroTrace slide)
variable {s n r k : ℕ} {p : Binary}
open FaceConditions Recovery
variable {F : Triple.Form}

theorem diag_shift (h : TriJac s F) (r : ℕ) (hr : r ≤ s) (x y : ℚ) :
    2*rise 0 (diag F s r) x y =
      ∑ i ∈ range (r+1), atom i x * interleave F s (r-i) x y := by
  rw [rise_diag,Period.expand]
  cases r with
  | zero => simp [interleave]
  | succ r =>
    let t := fun i j => atom j x * (F (r-j-i) (s-(r-j)) i / (scale (r-j-i)*scale i) *
      (y^(2*(i+1))*x^(2*(r-j-i+1))))
    calc
      _ = ∑ i ∈ range (r+1), ∑ j ∈ range (r-i+1), t i j := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro i hi
        have u := Nat.le_of_lt_succ (mem_range.mp hi)
        have e := h.move (r-i+1) i (s-(r+1))
        rw [Period.coeff_jump _ (j:=r-i) (by omega),halves_jump (f:=level F (s-(r+1)))
          (fun a b => h.skew a b _),e,neg_div,neg_mul,neg_neg]
        exact lower_scaled F s r i u hr x y
      _ = _ := by
        rw [sum_triangle r t,sum_range_succ (fun i => atom i x *
          interleave F s (r+1-i) x y) (r+1),Nat.sub_self,interleave,mul_zero,add_zero]
        apply sum_congr rfl
        intro j hj
        have := mem_range.mp hj
        rw [show r+1-j=r-j+1 by omega,interleave,encode_rev _ _ y x,FaceConditions.encode,mul_sum]
        apply sum_congr rfl
        intro i _
        unfold t
        rw [mul_comm (scale i)]

theorem diag_link (h : TriJac s F) (r : ℕ) (x y : ℚ) :
    interleave F s (r+1) x y - interleave F s (r+1) y x =
      x^2*y^2*diag F s r x y := by
  rw [interleave,encode_rev _ _ x y,diag,
    halves_encode (f:=level F (s-r)) (fun i j => h.skew i j _)]
  rw [FaceConditions.encode,FaceConditions.encode,FaceConditions.encode,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have e : F i (s-r) (r-i) - F (r-i) (s-r) i = level F (s-r) i (r-i) := by
    unfold level
    linear_combination h.jac i (s-r) (r-i) - h.skew (s-r) (r-i) i - h.skew (r-i) i (s-r)
  rw [← e,sub_div,sub_mul]

theorem diag_chain (h : TriJac s F) : Chain 0 s (diag F s) (interleave F s) := by
  refine ⟨?_,fun r _ => form_parity _ _,?_,fun r _ => diag_link h r,diag_shift h⟩
  · intro r _
    rw [zero_add]
    exact Period.homogeneous _ _
  intro x y
  rfl

#print axioms TasakaFour.Column.Series.diag_chain
end
end TasakaFour.Column.Series
