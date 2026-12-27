import FourSquareRaise

/-! # Evaluating the first surviving coefficient on a coordinate plane -/
namespace TasakaFour.Column.Square
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series
variable {n b r a i j k l : ℕ} {F G : Tensor} {P : Triple.Form}
variable {U S : Q3} {d : ℕ} {R : Q4}
variable {m : ℕ}

theorem four_end (G : Tensor) (d : ℕ) (x y z t : ℚ) :
    four d G x y z t =
      ∑ i ∈ range (d+1), tri (d-i) (fun a b c => G a b c i) x y z * mono i t := by
  rw [four_back,four_back,four_front]
  rfl

def boundary (G : Tensor) (d m i : ℕ) : Q3 := fun x y t =>
  if m ≤ i then
    tri (d-i) (fun a b c => G a b c i) x y (-(x+y+t)) *
      (t^(2*(i-m))/(2*i).factorial) else 0

theorem tri_h (d : ℕ) (P : Triple.Form) {p q r : Q3} (u : H 1 p)
    (v : H 1 q) (w : H 1 r) :
    H (2*d) (fun x y z => tri d P (p x y z) (q x y z) (r x y z)) := by
  unfold tri pile
  refine H.sum _ (fun i x y z => ∑ j ∈ range (d-i+1),
    P i j (d-i-j) * mono i (p x y z) * mono j (q x y z) * mono (d-i-j) (r x y z)) ?_
  intro i hi
  refine H.sum _ (fun j x y z =>
    P i j (d-i-j) * mono i (p x y z) * mono j (q x y z) * mono (d-i-j) (r x y z)) ?_
  intro j hj
  have := mem_range.mp hi
  have := mem_range.mp hj
  convert (((mono_h u i).scale (P i j (d-i-j))).mul (mono_h v j)).mul
    (mono_h w (d-i-j)) using 1
  omega

theorem boundary_h (G : Tensor) (d m i : ℕ) (hi : i∈range (d+1)) :
    H (2*(d-m)) (boundary G d m i) := by
  have := mem_range.mp hi
  unfold boundary
  by_cases h : m ≤ i
  · simp only [ite_eq_left h,div_eq_inv_mul]
    convert (tri_h (d-i) (fun a b c => G a b c i)
      H.xx H.yy ((H.xx.add H.yy).add H.zz).neg).mul
        ((H.zz.pow (2*(i-m))).scale (((2*i).factorial : ℚ)⁻¹)) using 1
    omega
  simp only [ite_eq_right h]
  exact H.zero

theorem extract (G : Tensor) (e : m ≤ d) (v : ∀ a b c i, i<m → G a b c i=0) :
    ∃ S, H (2*(d-m)) S ∧
      (∀ x y t, four d G x y (-(x+y+t)) t = t^(2*m)*S x y t) ∧
      ∀ x y, S x y 0 = tri (d-m) (fun a b c => G a b c m) x y (x+y) /
        (2*m).factorial := by
  refine ⟨_,H.sum _ (boundary G d m) (boundary_h G d m),?_,?_⟩
  · intro x y t
    rw [four_end,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [boundary]
    split
    · rw [mono,show t^(2*i)=t^(2*m)*t^(2*(i-m)) by rw [← pow_add]; congr 1; omega]
      ring
    · simp only [tri,pile,v _ _ _ i (by omega),zero_mul,sum_const_zero,mul_zero]
  intro x y
  rw [sum_eq_single_of_mem m (mem_range.mpr (by omega)) (by
    intro i _ ne
    rw [boundary]
    split
    · rw [zero_pow (by omega : 2*(i-m)≠0),zero_div,mul_zero]
    rfl)]
  simp only [boundary,le_refl,ite_true,Nat.sub_self,Nat.mul_zero,pow_zero,add_zero,
    tri,pile,mono_neg,mul_one_div]

#print axioms TasakaFour.Column.Square.extract
end
end TasakaFour.Column.Square
