import FourThreeDefect

/-! # Characterization of the depth-three kernel by a single defect -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}

theorem comm_jacobi (W : Triple.Form) : Jacobi (Triple.comm W) := by
  refine ⟨Triple.flip W,?_⟩
  intro x y a
  unfold Triple.comm Triple.cut
  ring

theorem comm_shear (e : Triple.Full W) (x y a : ℕ) :
    shear (Triple.comm W) x y a = W a y x - W a x y := by
  have v := shear_diff (comm_jacobi W) x y a
  have u := e a y x
  have l := e a x y
  simp only [neg_jump,Triple.comm,Triple.cut,lowerSum,mul_sub,sum_sub_distrib] at v u l ⊢
  linear_combination v + u - l

theorem comm_inverse (e : Triple.Full W) : reconstruct (Triple.comm W) = W := by
  funext x y a
  have m (i j : ℕ) : Triple.comm W i j y - shear (Triple.comm W) i j y =
      W i j y - W j i y := by
    rw [comm_shear e]
    unfold Triple.comm Triple.cut
    ring
  have u := e a y x
  simp only [reconstruct,m]
  simp only [comm_shear e,neg_jump,lowerSum,mul_sub,sum_sub_distrib] at u ⊢
  linear_combination -u

theorem three_iff (p : Jacobi P) :
    (∀ x y a, threeDefect P x y a = 0) ↔
    ∃! W : Triple.Form, Triple.Full W ∧ Triple.comm W = P := by
  constructor
  · intro z
    refine ⟨reconstruct P,⟨p.reconstruct_full z,?_⟩,?_⟩
    · funext x y a
      rw [p.reconstruct_comm,z,add_zero]
    intro W e
    rw [← e.2,comm_inverse e.1]
  rintro ⟨W,⟨e,rfl⟩,_⟩ x y a
  have v := p.reconstruct_comm x y a
  rw [comm_inverse e] at v
  linear_combination -v

#print axioms TasakaFour.Column.Curvature.comm_shear
#print axioms TasakaFour.Column.Curvature.comm_inverse
#print axioms TasakaFour.Column.Curvature.three_iff
end
end TasakaFour.Column.Curvature
