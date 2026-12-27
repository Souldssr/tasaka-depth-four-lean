import FourSquareEval

/-! # Symmetries and degree of the polynomial -/
namespace TasakaFour.Column.Square
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series
variable {n b r a i j k l : ℕ} {F G : Tensor} {P : Triple.Form}

theorem mono_h {f : Q3} (m : H 1 f) (i : ℕ) :
    H (2*i) (fun x y z => mono i (f x y z)) := by
  simpa only [mono,div_eq_inv_mul] using (m.pow (2*i)).scale (((2*i).factorial : ℚ)⁻¹)

theorem four_h (d : ℕ) (G : Tensor) {p q s t : Q3} (u : H 1 p) (v : H 1 q)
    (w : H 1 s) (e : H 1 t) : H (2*d) (fun x y z =>
      four d G (p x y z) (q x y z) (s x y z) (t x y z)) := by
  simp only [four,tri,pile,sum_mul]
  refine H.sum _ (fun i x y z => ∑ j ∈ range (d-i+1),
    ∑ k ∈ range (d-i-j+1), G i j k (d-i-j-k) * mono j (q x y z) *
      mono k (s x y z) * mono (d-i-j-k) (t x y z) * mono i (p x y z)) ?_
  intro i hi
  refine H.sum _ (fun j x y z => ∑ k ∈ range (d-i-j+1),
    G i j k (d-i-j-k) * mono j (q x y z) * mono k (s x y z) *
      mono (d-i-j-k) (t x y z) * mono i (p x y z)) ?_
  intro j hj
  refine H.sum _ (fun k x y z => G i j k (d-i-j-k) * mono j (q x y z) *
    mono k (s x y z) * mono (d-i-j-k) (t x y z) * mono i (p x y z)) ?_
  intro k hk
  have := mem_range.mp hi
  have := mem_range.mp hj
  have := mem_range.mp hk
  convert ((((mono_h v j).scale (G i j k (d-i-j-k))).mul (mono_h w k)).mul
    (mono_h e (d-i-j-k))).mul (mono_h u i) using 1
  omega

theorem four_front (d : ℕ) (G : Tensor) (u x y z : ℚ) :
    four d G u x y z = four d (fun i j k l => G j i k l) x u y z := by
  rw [four_band,four_band,band,band,sum_triangle]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [show d-i-j=d-j-i by omega,mul_right_comm]

theorem four_back (d : ℕ) (G : Tensor) (u x y z : ℚ) :
    four d G u x y z = four d (fun i j k l => G i l j k) u y z x := by
  rw [four,four]
  apply sum_congr rfl
  intro i _
  rw [tri_cycle]

theorem four_second (d : ℕ) (G : Tensor) (u x y z : ℚ) :
    four d G u x y z = four d (fun i j k l => G i k j l) u y x z := by
  rw [four,four]
  apply sum_congr rfl
  intro i _
  rw [tri,tri,pile,pile,sum_triangle]
  congr 1
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  rw [show d-i-j-k=d-i-k-j by omega,mul_right_comm (G _ _ _ _)]

#print axioms TasakaFour.Column.Square.four_h
end
end TasakaFour.Column.Square
