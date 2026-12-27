import FourTriangleRecover

/-! # Detecting each divided power in a four-variable form -/
namespace TasakaFour.Column.Pentagon
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series Square
variable {f g : Bi} {a b s t : ℚ}
variable {F G : Tensor} {n i j k l r d : ℕ}

theorem mono_along {p : ℚ → ℚ} (u : Along p) (i : ℕ) :
    Along (fun x => mono i (p x)) := by
  simp only [mono,div_eq_mul_inv]
  exact (u.pow _).mul (Along.cn _)

theorem four_along (d : ℕ) (G : Tensor) {p q r t : ℚ → ℚ} (u : Along p) (v : Along q)
    (w : Along r) (h : Along t) :
    Along (fun x => four d G (p x) (q x) (r x) (t x)) := by
  simp only [four,tri,pile,sum_mul]
  refine Along.total (u := fun i x => ∑ j ∈ range (d-i+1), ∑ k ∈ range (d-i-j+1),
    G i j k (d-i-j-k) * mono j (q x) * mono k (r x) * mono (d-i-j-k) (t x) *
    mono i (p x)) _ ?_
  intro i _
  refine Along.total (u := fun j x => ∑ k ∈ range (d-i-j+1),
    G i j k (d-i-j-k) * mono j (q x) * mono k (r x) * mono (d-i-j-k) (t x) *
    mono i (p x)) _ ?_
  intro j _
  refine Along.total (u := fun k x =>
    G i j k (d-i-j-k) * mono j (q x) * mono k (r x) * mono (d-i-j-k) (t x) *
    mono i (p x)) _ ?_
  intro k _
  exact ((((Along.cn _).mul (mono_along v _)).mul (mono_along w _)).mul
    (mono_along h _)).mul (mono_along u _)

open Polynomial in
theorem mono_detect {g : ℕ → ℚ} (h : ∀ x, ∑ j ∈ range (d+1), g j * mono j x = 0)
    (hi : i ≤ d) : g i = 0 := by
  let p := fun j => Polynomial.C (g j / (2*j).factorial) * Polynomial.X^(2*j)
  have u : ∑ j ∈ range (d+1), p j = 0 := by
    apply Polynomial.funext
    intro x
    rw [eval_finsetSum,eval_zero,← h x]
    apply sum_congr rfl
    intro j _
    unfold p
    rw [eval_mul,eval_C,eval_pow,eval_X,mono]
    ring
  have v := congrArg (fun q : ℚ[X] => q.coeff (2*i)) u
  rw [finsetSum_coeff,coeff_zero,sum_eq_single_of_mem i (mem_range.mpr (by omega))] at v
  · simpa [p,coeff_C_mul,coeff_X_pow,Nat.factorial_ne_zero] using v
  intro j _ ne
  simp [p,coeff_C_mul,coeff_X_pow,show 2*i≠2*j by omega]

theorem band_detect {g : Slice} (h : ∀ x y, band d g x y = 0) (v : i+j ≤ d) :
    g i j = 0 := by
  apply mono_detect (d:=d-i) _ (by omega : j≤d-i)
  intro y
  refine mono_detect (d:=d) (g:=fun a => ∑ b ∈ range (d-a+1), g a b * mono b y)
    ?_ (by omega : i≤d)
  intro x
  simp only [sum_mul,mul_right_comm (g _ _) (mono _ y)]
  exact h x y

theorem four_detect (h : ∀ x y z w, four d F x y z w = 0) (v : i+j+k+l=d) :
    F i j k l = 0 := by
  have a (z w : ℚ) : pairEval (d-i-j) (F i j) z w = 0 :=
    band_detect (g:=fun i j => pairEval (d-i-j) (F i j) z w)
      (fun x y => (four_band F d x y z w).symm.trans (h x y z w)) (by omega)
  have b : (fun k => F i j k (d-i-j-k) * mono (d-i-j-k) 1) k = 0 := by
    apply mono_detect (d:=d-i-j) _ (by omega : k≤d-i-j)
    intro z
    simp only [mul_right_comm (F _ _ _ _) (mono _ 1)]
    exact a z 1
  simp only [show d-i-j-k=l by omega] at b
  exact (mul_eq_zero.mp b).resolve_right (by unfold mono; positivity)

#print axioms TasakaFour.Column.Pentagon.four_detect
end
end TasakaFour.Column.Pentagon
