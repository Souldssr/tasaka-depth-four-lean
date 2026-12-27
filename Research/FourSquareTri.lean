import FourSquareSides

/-! # Polynomial interpretation of the positive part of the trace -/
namespace TasakaFour.Column.Square
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series
variable {n b r a i j k l : ℕ} {F G : Tensor} {P : Triple.Form}

def tri (d : ℕ) (P : Triple.Form) : Q3 := fun x y z =>
  pile d (fun i j k => P i j k * mono i x * mono j y * mono k z)

theorem tri_cycle (d : ℕ) (P : Triple.Form) (x y z : ℚ) :
    tri d P x y z = tri d (fun i j k => P k i j) y z x := by
  rw [tri,tri,pile_cycle,pile,pile]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem tri_add (d : ℕ) (P Q : Triple.Form) (x y z : ℚ) :
    tri d (fun i j k => P i j k + Q i j k) x y z = tri d P x y z + tri d Q x y z := by
  simp only [tri,pile,add_mul,sum_add_distrib]

theorem tri_two (G : ℕ → ℕ → Triple.Form) (r a b : ℕ) (x y z : ℚ) :
    triPower (fun u v w => two (fun i j => G i j u v w) a b) r x y z =
      two (fun i j => triPower (G i j) r x y z) a b := by
  simp only [triPower,two,jump,add_mul,sum_add_distrib,sum_mul,mul_sum,← mul_assoc,
    ← sum_sub_distrib,← sub_mul]
  congr 1
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

theorem spread_power (F : Tensor) (r a b : ℕ) (x y z : ℚ) :
    triPower (spreadCoeff F a b) r x y z = spread F r a b x y z := by
  simp only [spreadCoeff,triPower,roll,Series.spread,radial,sub_mul,sum_sub_distrib]

theorem trace_zeros (h : System n F) (b a i : ℕ) : trace (tensor F b) a 0 0 i = 0 := by
  rw [trace,mix_zero h,mix_zero h]
  have e := mix_last h b a i 0 0
  linarith

theorem trace_same (h : System n F) (b a i j : ℕ) :
    trace (tensor F b) a i i j = 0 := by
  rw [trace]
  linarith [mix_last h b a i i j,mix_last h b a j i i]

theorem trace_small (h : System n F) (b a d : ℕ) (v : d<3) (x y z : ℚ) :
    tri d (trace (tensor F b) a) x y z = 0 := by
  rw [tri,pile]
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  have := mem_range.mp hi
  have := mem_range.mp hj
  have w (s t u : ℕ) (e : s=t ∨ t=u ∨ u=s) : trace (tensor F b) a s t u = 0 := by
    rcases e with e|e|e
    · rw [e,trace_same h]
    · rw [trace_cycle,e,trace_same h]
    rw [trace_cycle,trace_cycle,e,trace_same h]
  rw [w _ _ _ (by omega),zero_mul,zero_mul,zero_mul]

#print axioms TasakaFour.Column.Square.trace_small
end
end TasakaFour.Column.Square
