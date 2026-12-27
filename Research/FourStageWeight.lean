import FourStageDescent

/-! # A depth-three vector for each stage above a cutoff -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {b h : ℕ}

theorem lower_off {u a : ℕ} {g : Slice} (z : ∀ i j, i+j=a+u → g i j = 0) :
    lowerSum g a u = 0 := by
  apply sum_eq_zero
  intro i hi
  have := mem_range.mp hi
  rw [z _ _ (by omega),mul_zero]

theorem shear_off (p : Jacobi P) (x y a : ℕ)
    (z : ∀ i j k, i+j+k=x+y+a → P i j k = 0) : shear P x y a = 0 := by
  have v := shear_diff p x y a
  rw [z _ _ _ rfl,sub_zero,lower_off (fun i j r => z _ _ _ (by omega)),
    lower_off (fun i j r => z _ _ _ (by omega)),sub_zero] at v
  exact v

theorem stage_wt (wt : ∀ x y a d, F x y a d ≠ 0 → x+y+a+d=n)
    (p : ∀ d, Jacobi (fun x y z => F x y z d)) (x y a b : ℕ)
    (v : stage F b x y a ≠ 0) : x+y+a+b=n := by
  by_contra u
  apply v
  refine shear_off (p a) _ _ _ ?_
  intro i j k t
  by_contra z
  have := wt _ _ _ _ z
  omega

theorem reconstruct_wt (p : Jacobi P) (wt : ∀ x y a, P x y a ≠ 0 → x+y+a+b=n)
    (x y a : ℕ) (v : reconstruct P x y a ≠ 0) : x+y+a+b=n := by
  by_contra u
  have z (i j k : ℕ) (t : i+j+k=x+y+a) : P i j k = 0 := by
    by_contra m
    have := wt _ _ _ m
    omega
  have w (i j k : ℕ) (t : i+j+k=x+y+a) : shear P i j k = 0 :=
    shear_off p _ _ _ (fun r l m e => z _ _ _ (by omega))
  apply v
  rw [reconstruct,lower_off (by
    intro i j r
    rw [z _ _ _ (by omega),w _ _ _ (by omega),sub_zero]),
    lower_off (fun i j r => w _ _ _ (by omega)),sub_zero]

theorem System.step (f : System n F) (u : EndPeak F h) (t : h ≤ b) :
    let W := reconstruct (stage F b)
    Triple.Full W ∧ Triple.comm W = stage F b ∧
    (∀ x y a, W x y a ≠ 0 → x+y+a+b=n) ∧
    (∀ x y k, h < k → Triple.comm W x y k = 0) := by
  have j := stage_jacobi f.sym f.jac b
  obtain ⟨W,⟨e,hW⟩,_⟩ := u.column f.sym f.jac f.eqn b t
  refine ⟨?_,?_,reconstruct_wt j (fun x y a => stage_wt f.wt f.jac x y a b),?_⟩
  · rwa [← hW,comm_inverse e]
  · rw [← hW,comm_inverse e]
  intro x y k hk
  rw [← hW,comm_inverse e,hW]
  exact shear_off (f.jac k) _ _ _ (fun i j a _ => u.stop _ _ _ _ hk)

#print axioms TasakaFour.Column.Curvature.stage_wt
#print axioms TasakaFour.Column.Curvature.System.step
end
end TasakaFour.Column.Curvature
