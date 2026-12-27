import FourPolynomialRead

/-! # An injective five-variable reading on the hyperplane -/
namespace TasakaFour.Column.Pentagon
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery Series Square
variable {F G : Tensor} {n i j k l r d : ℕ}

def positive (F : Tensor) : Tensor
  | i+1,j+1,k+1,l+1 => F i j k l
  | _,_,_,_ => 0

def base (n : ℕ) (F : Tensor) : Q4 := four (n+4) (positive F)
def endPair (n : ℕ) (F : Tensor) (c d : ℚ) : Bi := fun x y => base n F x y c d

theorem edge_end (h : System n F) (c d : ℚ) : Edge (endPair n F c d) := by
  unfold endPair base
  refine ⟨fun u v => four_along _ _ u v (Along.cn _) (Along.cn _),?_,?_,?_⟩
  · intro x y
    have m : (fun i j k l => positive F j i k l) = fun i j k l => -positive F i j k l := by
      funext i j k l
      cases i <;> cases j <;> cases k <;> cases l <;> simp only [positive,neg_zero]
      exact (h.jac _).swap _ _ _
    rw [four_front,m]
    simp only [four,tri,pile,neg_mul,sum_neg_distrib]
  · intro x y
    simp only [four,mono_neg]
  intro y
  rw [four]
  apply sum_eq_zero
  rintro (_|i) _
  · simp [tri,pile,positive]
  · simp [mono]

def reading (n : ℕ) (F : Tensor) (t a b c d : ℚ) :=
  pairShift (endPair n F c d) a b t

def Masked (n : ℕ) (F : Tensor) : Prop :=
  ∀ t a b c d, a+b+c+d=0 → reading n F t a b c d = 0

namespace Masked
variable (h : System n F) (w : Masked n F)
include h w
theorem off (c d : ℚ) (ne : c+d≠0) (x y : ℚ) : base n F x y c d = 0 := by
  refine (edge_end h c d).of_invisible (neg_ne_zero.mpr ne) ?_ x y
  intro a b t s
  exact w t a b c d (by linarith)

theorem all (x y c d : ℚ) : base n F x y c d = 0 := by
  by_cases p : c+d=0
  · by_cases e : c+ -d=0
    · have a : c=0 := by linarith
      subst c
      unfold base four
      apply sum_eq_zero
      intro i _
      apply mul_eq_zero_of_left
      unfold tri pile
      apply sum_eq_zero
      intro j _
      apply sum_eq_zero
      rintro (_|k) _
      · simp [positive]
      · simp [mono]
    have u := w.off h c (-d) e x y
    simpa only [base,four,tri,pile,mono_neg] using u
  exact w.off h c d p x y

theorem zero (i j k l : ℕ) : F i j k l = 0 := by
  by_contra z
  have e := h.wt i j k l z
  exact z (four_detect (F:=positive F) (d:=n+4) (w.all h)
    (i:=i+1) (j:=j+1) (k:=k+1) (l:=l+1) (by omega))

end Masked

theorem visible_failure (z : ¬TasakaSpec.IsomorphismAt (2*n+12)) :
    ∃ F : Tensor, System n F ∧ ∃ t a b c d : ℚ, a+b+c+d=0 ∧ reading n F t a b c d ≠ 0 := by
  obtain ⟨F,h,i,j,k,l,ne⟩ := system_failure z
  refine ⟨F,h,?_⟩
  by_contra! e
  exact ne (Masked.zero h e _ _ _ _)

#print axioms TasakaFour.Column.Pentagon.Masked.zero
#print axioms TasakaFour.Column.Pentagon.visible_failure
end
end TasakaFour.Column.Pentagon
