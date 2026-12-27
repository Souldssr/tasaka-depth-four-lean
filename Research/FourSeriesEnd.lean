import FourSeriesTri

/-!
# The last period has a zero input slice

At the extra coefficient the lower sum is a complete symmetric
binomial moment of a skew slice. This extends the chain one place
past the physical range of the last letter.
-/
namespace TasakaFour.Column.Series
noncomputable section
open Finset BrownThree Moments
open TasakaFour.SliceForm (Binary Hom Parity ZeroTrace slide)
variable {s n r k : ℕ} {p : Binary}
open FaceConditions Recovery
variable {F : Triple.Form}

def extra (F : Triple.Form) (s : ℕ) : Family := fun r =>
  if r ≤ s then diag F s r else fun _ _ => 0

private def pad (F : Triple.Form) : Triple.Form
  | _, 0, _ => 0
  | i, j+1, k => F i j k

private theorem end_zero (h : TriJac s F) (a i : ℕ) :
    lowerSum (level (pad F) i) (a+1) 0 = 0 := by
  have e : lowerSum (level (pad F) i) (a+1) 0 =
      -lowerSum (level (pad F) i) (a+1) 0 := by
    unfold lowerSum
    conv_lhs => rw [← sum_range_reflect _ (a+1)]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    have u := mem_range.mp hj
    rw [Curvature.bin_rev _ j u,level,level,show a+1-1-j=a-j by omega,
      show a+1+0-(a-j)=j+1 by omega,show a+1+0-j=a-j+1 by omega,pad,pad,h.skew _ j]
    ring
  exact neg_eq_self.mp e.symm

theorem end_sum (h : TriJac s F) (x y : ℚ) :
    (∑ j ∈ range (s+1+1), atom j x * interleave F s (s+1-j) x y) = 0 := by
  let t := fun i j => atom j x * (F (s-j-i) j i / (scale (s-j-i)*scale i) *
    (y^(2*(i+1))*x^(2*(s-j-i+1))))
  rw [sum_range_succ,Nat.sub_self,interleave,mul_zero,add_zero]
  calc
    _ = ∑ j ∈ range (s+1), ∑ i ∈ range (s-j+1), t i j := by
      apply sum_congr rfl
      intro j hj
      have := mem_range.mp hj
      rw [show s+1-j=s-j+1 by omega,interleave,show s-(s-j)=j by omega,
        encode_rev _ _ y x,FaceConditions.encode,mul_sum]
      apply sum_congr rfl
      intro i _
      unfold t
      rw [mul_comm (scale i)]
    _ = 0 := by
      rw [← sum_triangle s t]
      apply sum_eq_zero
      intro i hi
      have v := lower_scaled (pad F) (s+1) s i (by have := mem_range.mp hi; omega) le_rfl x y
      rw [Nat.sub_self,end_zero h,zero_div,zero_mul] at v
      rw [v]
      apply sum_congr rfl
      intro j hj
      have := mem_range.mp hj
      unfold t
      rw [show s+1-(s-j)=j+1 by omega,pad]

theorem extra_chain (h : TriJac s F) : Chain 0 (s+1) (extra F s) (interleave F s) := by
  have c := diag_chain h
  constructor
  · intro r _
    rw [extra]
    split
    · exact c.hom r ‹_›
    exact H.zero
  · intro r _
    rw [extra]
    split
    · exact c.parity r ‹_›
    exact ⟨fun _ _ => rfl,fun _ _ => by simp⟩
  · exact c.first
  · intro r hr x y
    rw [extra,ite_eq_left (by omega : r≤s)]
    exact diag_link h _ _ _
  intro r hr x y
  by_cases g : r≤s
  · rw [extra,ite_eq_left g]
    exact diag_shift h _ g x y
  rw [show r=s+1 by omega,end_sum h,extra,ite_eq_right (by omega : ¬s+1≤s)]
  simp [rise]

#print axioms TasakaFour.Column.Series.extra_chain
end
end TasakaFour.Column.Series
