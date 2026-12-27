import FourCurvePlane

/-! # A linear lift for the two-letter equation on the sum-zero plane -/
namespace TasakaFour.Column.Series
noncomputable section
open Finset BrownThree Moments Curvature FaceConditions Recovery
variable {s n r k : ℕ} {P U : Triple.Form}
variable {f g : Slice} {R T : Q3}

structure Lift (r : ℕ) (f : Slice) (R : Q3) : Prop where
  hom : H (2*r+4) R
  swap : ∀ x y z, R x y z = -R x z y
  even : ∀ x y z, R x y (-z) = R x y z
  read : ∀ x y, (R x y (x+y) + R x y (x-y))/2 = FaceConditions.encode r f x y

theorem Lift.sub (h : Lift r f R) (k : Lift r g T) :
    Lift r (fun i j => f i j - g i j) (fun x y z => R x y z - T x y z) := by
  refine ⟨h.hom.sub k.hom,fun x y z => ?_,fun x y z => ?_,fun x y => ?_⟩
  · rw [h.swap x y z,k.swap x y z]
    ring
  · rw [h.even,k.even]
  have l := h.read x y
  have u := k.read x y
  simp only [FaceConditions.encode,sub_div,sub_mul,sum_sub_distrib] at l u ⊢
  linear_combination l - u

theorem Lift.zero (h : Lift r f R) (v : ∀ i j, i+j=r → f i j = 0) (x y : ℚ) :
    R x y (x+y) = 0 := by
  have a (u w : ℚ) : R u w (u+w) = -R u w (u-w) := by
    have e := h.read u w
    have z : FaceConditions.encode r f u w = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [v _ _ (by have := mem_range.mp hi; omega),zero_div,zero_mul]
    rw [z] at e
    linarith
  have p := h.hom.comp H.yy H.xx (H.yy.add H.xx)
  have g (i j _k : ℚ) : R j (i+j) (j+(i+j)) = R j i (j+i) := by
    rw [a,show j-(i+j)= -i by ring,h.even,h.swap j (i+j) i,neg_neg,add_comm i j]
  have e := p.period g y x 0
  rw [e]
  have z := a x 0
  rw [sub_zero,add_zero] at z
  rw [add_zero]
  linarith

theorem Lift.unique (h : Lift r f R) (k : Lift r f T) (x y : ℚ) :
    R x y (x+y) = T x y (x+y) :=
  sub_eq_zero.mp ((h.sub k).zero (fun _ _ _ => sub_self _) x y)

theorem triPower_hom (U : Triple.Form) (r : ℕ) : H (2*(r+1)+4) (triPower U r) := by
  apply H.sum (range (r+1)) (fun i x y z => ∑ j ∈ range (r-i+1),
    U i j (r-i-j) * divided i x * divided j y * divided (r-i-j) z)
  intro i hi
  apply H.sum _ (fun j x y z => U i j (r-i-j) * divided i x * divided j y * divided (r-i-j) z)
  intro j hj
  have := mem_range.mp hi
  have := mem_range.mp hj
  have e := H.atom (2+2*i) (2+2*j) (2+2*(r-i-j))
    (U i j (r-i-j) / (scale i * scale j * scale (r-i-j)))
    (show (2+2*i)+(2+2*j)+(2+2*(r-i-j))=2*(r+1)+4 by omega)
  convert e using 1
  funext x y z
  simp only [divided,atom,pow_add]
  ring

theorem curvature_lift (p : Jacobi P) (r a : ℕ) :
    Lift (r+1) (fun i j => curvature P i j a) (triPower (rotateThree P a) r) := by
  refine ⟨triPower_hom _ _,triPower_last (skewer_rotate p a) r,?_,?_⟩
  · intro x y z
    simp only [triPower,divided_neg]
  intro x y
  have t := curve_power P r a x y
  obtain ⟨u,w⟩ := power_diag (skewer_rotate p a) r x y
  dsimp only at t
  rw [u,w,sub_zero,sub_zero] at t
  rw [t,mul_sum,FaceConditions.encode]
  apply sum_congr rfl
  intro i _
  rw [show 2*(i+1)=2*i+2 by omega,show 2*(r+1-i+1)=2*(r+1-i)+2 by omega,
    pow_add,pow_add]
  unfold atom
  ring

#print axioms TasakaFour.Column.Series.Lift.unique
#print axioms TasakaFour.Column.Series.curvature_lift
end
end TasakaFour.Column.Series
