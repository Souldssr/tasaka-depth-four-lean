import FourSquareExtract

/-! # A common lower bound on the four indices -/
namespace TasakaFour.Column.Square
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series
variable {n b r a i j k l : ℕ} {F G : Tensor} {P : Triple.Form}
variable {U S : Q3} {d : ℕ} {R : Q4}
variable {h : ℕ}

def floorAt (F : Tensor) (h : ℕ) : Prop :=
  ∀ i j k l, i<h ∨ j<h ∨ k<h ∨ l<h → F i j k l = 0

theorem shifted_first (s : System n F) (w : floorAt F h) (g : b ≤ h) (x y z : ℕ) :
    first F x y z b = F x y z b := by
  have e (x y : ℕ) : lowerSum (fun i j => F i j x z) b y = 0 := by
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    dsimp only
    rw [w _ _ _ _ (by omega),mul_zero]
  have m := shear_diff (s.jac z) x y b
  rw [e,e,sub_self] at m
  exact (sub_eq_zero.mp m).trans (s.sym _ _ _ _)

theorem low_extend (s : System n F) (w : floorAt F h) (g : b ≤ h)
    (i j k l : ℕ) (q : i ≤ h ∨ j ≤ h ∨ k ≤ h ∨ l+b<h) :
    extend F b i j k l = 0 := by
  rcases i with _|i
  · rfl
  rcases j with _|j
  · rfl
  rcases k with _|k
  · rfl
  cases l with
  | zero => rw [extend,shifted_first s w g,w _ _ _ _ (by omega)]
  | succ l => rw [extend,w _ _ _ _ (by omega)]

theorem low_tensor (s : System n F) (w : floorAt F h) (g : b ≤ h)
    (i j k l : ℕ) (e : l<h-b) : tensor F b i j k l = 0 := by
  rw [tensor,low_extend s w g _ _ _ _ (by omega),low_extend s w g _ _ _ _ (by omega),
    low_extend s w g _ _ _ _ (by omega),low_extend s w g _ _ _ _ (by omega)]
  ring

def pad (P : Triple.Form) : Triple.Form
  | i+1,j+1,k+1 => P i j k
  | _,_,_ => 0

def bottom (F : Tensor) (h : ℕ) := pad (fun i j k => F i j k h)

theorem low_lead (s : System n F) (w : floorAt F h) (g : b ≤ h)
    (i j k : ℕ) : tensor F b i j k (h-b) = bottom F h i j k := by
  rw [tensor,low_extend s w g i j (h-b) k (by omega),
    low_extend s w g k (h-b) i j (by omega),low_extend s w g k (h-b) j i (by omega),
    sub_zero,add_zero,sub_zero]
  rcases i with _|i
  · rfl
  rcases j with _|j
  · rfl
  rcases k with _|k
  · rfl
  rw [bottom,pad]
  cases v : h-b with
  | zero => rw [extend,shifted_first s w g,show b=h by omega]
  | succ l => rw [extend,show l+b+1=h by omega]

#print axioms TasakaFour.Column.Square.low_lead
end
end TasakaFour.Column.Square
