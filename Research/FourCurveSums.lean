import FourWordCurvature
import FourSeriesTable

/-! # Reindexing a pair of shifts as a sum over a tetrahedron -/
namespace TasakaFour.Column.Series
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery
variable {s n r k : ℕ} {P U : Triple.Form}

theorem shift_pairs (r : ℕ) (f : ℕ → ℕ → ℕ → ℚ) :
    (∑ b ∈ range (r+2), ∑ i ∈ range b, ∑ j ∈ range (r+1-b), f b i j) =
      ∑ i ∈ range (r+1), ∑ j ∈ range (r-i+1),
        ∑ t ∈ range (r-i-j), f (i+1+t) i j := by
  rw [sum_range_succ']
  simp only [sum_range_zero,add_zero]
  have step : (∑ b ∈ range (r+1), ∑ i ∈ range (b+1), ∑ j ∈ range (r+1-(b+1)),
        f (b+1) i j) =
      ∑ w ∈ range (r+1), ∑ i ∈ range (r-w+1), ∑ j ∈ range w, f (r-w+1) i j := by
    conv_lhs => rw [← sum_range_reflect _ (r+1)]
    apply sum_congr rfl
    intro w hw
    have := mem_range.mp hw
    rw [show r+1-1-w=r-w by omega,show r+1-(r-w+1)=w by omega]
  rw [step,sum_triangle]
  apply sum_congr rfl
  intro i hi
  have p := mem_range.mp hi
  conv_lhs => rw [← sum_range_reflect _ (r-i+1)]
  have g (t : ℕ) : ∑ j ∈ range (r-i-t+1),
      (if j < r-i-t then f (i+1+t) i j else 0) = ∑ j ∈ range (r-i-t), f (i+1+t) i j := by
    rw [sum_range_succ,ite_eq_right (lt_irrefl _),add_zero]
    exact sum_congr rfl fun j hj => ite_eq_left (mem_range.mp hj)
  calc
    _ = ∑ t ∈ range (r-i+1), ∑ j ∈ range (r-i-t+1),
        (if j < r-i-t then f (i+1+t) i j else 0) := by
      apply sum_congr rfl
      intro t ht
      have := mem_range.mp ht
      rw [g,show r-i+1-1-t=r-i-t by omega,show r-(r-i-t)+1=i+1+t by omega]
    _ = _ := by
      rw [sum_triangle]
      apply sum_congr rfl
      intro j hj
      have := mem_range.mp hj
      rw [sum_range_succ,ite_eq_right (by omega),add_zero]
      apply sum_congr rfl
      intro t ht
      exact ite_eq_left (by have := mem_range.mp ht; omega)

theorem bin_atom (i t : ℕ) (x : ℚ) :
    bin (i+1+t) i * atom (i+1+t) x = x^2 * atom i x * atom t x := by
  have e := bin_ratio (i+t) t (by omega)
  rw [show i+t-t=i by omega,show i+t+1=i+1+t by omega] at e
  unfold atom
  rw [show 2*(i+1+t)=2+2*i+2*t by omega,pow_add,pow_add]
  calc
    _ = (bin (i+1+t) i / scale (i+1+t)) * (x^2*x^(2*i)*x^(2*t)) := by ring
    _ = _ := by rw [e]; ring

theorem curve_coeff (P : Triple.Form) (r a : ℕ) (x y : ℚ) :
    (∑ b ∈ range (r+2), curvature P b (r+1-b) a * atom b x * atom (r+1-b) y) =
    ∑ i ∈ range (r+1), ∑ j ∈ range (r-i+1),
      rotateThree P a i j (r-i-j) * atom i x * atom j y *
        (x^2*y^2 * ∑ t ∈ range (r-i-j), atom t x * atom (r-i-j-1-t) y) := by
  simp only [curvature,sum_mul]
  rw [shift_pairs]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro t ht
  have := mem_range.mp ht
  rw [show i+1+t+(r+1-(i+1+t))-i-j-1=r-i-j by omega,
    show r+1-(i+1+t)=j+1+(r-i-j-1-t) by omega]
  let u := r-i-j-1-t
  let v := rotateThree P a i j (r-i-j)
  calc
    _ = (bin (i+1+t) i * atom (i+1+t) x) *
      (bin (j+1+u) j * atom (j+1+u) y) * v := by unfold u v; ring
    _ = _ := by rw [bin_atom,bin_atom]; unfold u v; ring

#print axioms TasakaFour.Column.Series.curve_coeff
end
end TasakaFour.Column.Series
