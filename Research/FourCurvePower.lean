import FourCurveSums

/-! # The commutator on the plane x+y+z=0 -/
namespace TasakaFour.Column.Series
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery
variable {s n r k : ℕ} {P U : Triple.Form}

def divided (i : ℕ) (x : ℚ) := x^2 * atom i x

theorem divided_neg (i : ℕ) (x : ℚ) : divided i (-x) = divided i x := by
  rw [divided,divided,neg_sq,atom,atom,pow_mul,neg_sq,← pow_mul]

def triPower (U : Triple.Form) (r : ℕ) (x y z : ℚ) :=
  ∑ i ∈ range (r+1), ∑ j ∈ range (r-i+1),
    U i j (r-i-j) * divided i x * divided j y * divided (r-i-j) z

def skewer (U : Triple.Form) : Prop :=
  ∀ i j k, U i j k = -U j i k ∧ U i j k = -U i k j

theorem skewer_rotate (p : Jacobi P) (a : ℕ) : skewer (rotateThree P a) := by
  intro i j k
  unfold rotateThree
  constructor
  · rw [p.swap j i,p.swap i k,p.swap k j]
    ring
  rw [p.swap i k,p.swap k j,p.swap j i]
  ring

theorem triPower_last (h : skewer U) (r : ℕ) (x y z : ℚ) :
    triPower U r x y z = -triPower U r x z y := by
  rw [triPower,triPower,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_range_reflect _ (r-i+1),← sum_neg_distrib]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  rw [show r-i+1-1-j=r-i-j by omega,show r-i-(r-i-j)=j by omega,(h i j _).2]
  ring

theorem triPower_first (h : skewer U) (r : ℕ) (x y z : ℚ) :
    triPower U r x y z = -triPower U r y x z := by
  rw [triPower,triPower,sum_triangle,← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [show r-j-i=r-i-j by omega,(h i j _).1]
  ring

theorem power_diag (h : skewer U) (r : ℕ) (x y : ℚ) :
    triPower U r x y x = 0 ∧ triPower U r x y y = 0 := by
  have e (x y : ℚ) : triPower U r x y y = 0 :=
    neg_eq_self.mp (triPower_last h _ _ _ _).symm
  exact ⟨by rw [triPower_first h,e,neg_zero],e x y⟩

theorem divide_add (k : ℕ) (x y : ℚ) :
    (divided k (x+y) + divided k (x-y))/2 - divided k x - divided k y =
      x^2 * y^2 * ∑ t ∈ range k, atom t x * atom (k-1-t) y := by
  cases k with
  | zero =>
    simp only [divided,atom_zero,sum_range_zero,mul_zero]
    ring
  | succ k =>
    have h (z : ℚ) : divided (k+1) z = z^(2*(k+2))/scale (k+1) := by
      rw [divided,atom,show 2*(k+2)=2+2*(k+1) by omega,pow_add,mul_div_assoc]
    simp only [h,Nat.add_sub_cancel]
    have e := split_weight k x y
    unfold weight at e
    linear_combination e

#print axioms TasakaFour.Column.Series.power_diag
#print axioms TasakaFour.Column.Series.divide_add
end
end TasakaFour.Column.Series
