import FourSquareBand

/-! # The polynomial in four even variables -/
namespace TasakaFour.Column.Square
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series
variable {n b r a i j k l : ℕ} {F G : Tensor} {P : Triple.Form}

abbrev Q4 := ℚ → Q3

def four (d : ℕ) (G : Tensor) : Q4 := fun u x y z =>
  ∑ i ∈ range (d+1), tri (d-i) (G i) x y z * mono i u

def pairEval (d : ℕ) (g : Slice) (y z : ℚ) :=
  ∑ i ∈ range (d+1), g i (d-i) * mono i y * mono (d-i) z

theorem four_band (G : Tensor) (d : ℕ) (u x y z : ℚ) :
    four d G u x y z =
      band d (fun i j => pairEval (d-i-j) (G i j) y z) u x := by
  simp only [four,tri,pile,band,pairEval,sum_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

theorem pair_mix (G : Tensor) (d a j : ℕ) (y z : ℚ) :
    pairEval d (mix G a j) y z =
      ∑ i ∈ range (a+1), coeff a i * pairEval d (G i (a+j-i)) y z := by
  simp only [pairEval,mix,sum_mul,mul_sum,← mul_assoc]
  rw [sum_comm]

theorem four_shift (G : Tensor) (d : ℕ) (u x y z : ℚ) :
    (four d G u (x+u) y z + four d G u (x-u) y z)/2 =
    four d (mix G) u x y z := by
  rw [four_band,four_band,band_shift,four_band,band,band]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro j hj
  rw [pair_mix]
  congr 2
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp ha
  have := mem_range.mp hj
  have := mem_range.mp hi
  rw [show d-i-(a+j-i)=d-a-j by omega]

theorem mix_plane (h : System n F) (b d : ℕ) (u x y : ℚ) :
    let M := four d (mix (tensor F b))
    M u x y (x+y) + M u y (x+y) x + M u (x+y) x y = 0 := by
  dsimp only [four]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_eq_zero
  intro a _
  have p := trace_plane h b a (d-a) x y
  unfold trace at p
  rw [tri_add,tri_add] at p
  have c (P : Triple.Form) (r : ℕ) (x y z : ℚ) :
      tri r (fun i j k => P j k i) x y z = tri r P y z x :=
    tri_cycle _ (fun i j k => P j k i) _ _ _
  have e (P : Triple.Form) (r : ℕ) (x y z : ℚ) :
      tri r (fun i j k => P k i j) x y z = tri r P z x y :=
    (tri_cycle _ P _ _ _).symm
  rw [c (mix (tensor F b) a),e (mix (tensor F b) a)] at p
  rw [← add_mul,← add_mul,p,zero_mul]

#print axioms TasakaFour.Column.Square.four_shift
#print axioms TasakaFour.Column.Square.mix_plane
end
end TasakaFour.Column.Square
