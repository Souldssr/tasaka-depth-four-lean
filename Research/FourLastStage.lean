import FourThreeLaw

/-! # The free depth-three equation at and above the last index -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {h : ℕ}

def stage (F : Tensor) (b : ℕ) : Triple.Form := fun i j k => first F i j k b

theorem stage_jacobi (sym : ∀ x y a b, F x y a b = F x y b a)
    (p : ∀ b, Jacobi (fun x y z => F x y z b)) (b : ℕ) : Jacobi (stage F b) := by
  unfold stage
  simpa only [restore sym p] using (normalized sym).first_jac b

theorem stage_error (sym : ∀ x y a b, F x y a b = F x y b a)
    (p : ∀ b, Jacobi (fun x y z => F x y z b))
    (e : ClosedEq F) (x y a b : ℕ) :
    threeDefect (stage F b) x y a = spin F x y b a - spin (first F) x y b a +
      jump a b (spin F x y) := by
  have m : jump a b (side F x y) = jump a b (spin F x y) := by
    refine jump_eq ?_
    intro i j _
    rw [spin_side sym p,spin_side sym p]
    ring
  change wedge (fun i j => output F i j a b) x y + spin (first F) x y a b = _
  rw [e,two,m,spin_side sym p]
  ring

theorem LowThird.stage_law (u : LowThird h F)
    (sym : ∀ x y a b, F x y a b = F x y b a)
    (p : ∀ b, Jacobi (fun x y z => F x y z b))
    (e : ClosedEq F) (b : ℕ) (hb : h ≤ b) : ∀ x y a, threeDefect (stage F b) x y a = 0 := by
  have v : LowThird h (first F) := by
    intro i j k a t
    have z (x y r : ℕ) : F x y r k = 0 := (sym _ _ _ _).trans (u _ _ _ _ t)
    simp [first,shear,Mixed.tilt,halfK,pair,z]
  intro x y a
  have stop (i j : ℕ) (hl : h < i) : Curvature.spin F x y j i = 0 := by
    have z (r t k : ℕ) : F r t k i = 0 := (sym _ _ _ _).trans (u _ _ _ _ hl)
    simp [Curvature.spin,curvature,rotateThree,z]
  rw [stage_error sym p e,u.spin _ _ _ _ hb,v.spin _ _ _ _ hb,sub_self,zero_add]
  refine jump_vanish ?_
  intro i j t
  rw [u.spin _ _ _ _ (by omega),stop i j (by omega)]

theorem EndPeak.column (v : EndPeak F h)
    (sym : ∀ x y a b, F x y a b = F x y b a)
    (p : ∀ b, Jacobi (fun x y z => F x y z b))
    (e : ClosedEq F) (b : ℕ) (hb : h ≤ b) :
    ∃! W : Triple.Form, Triple.Full W ∧ Triple.comm W = stage F b := by
  have u : LowThird h F := fun _ _ _ _ t => (sym _ _ _ _).trans (v.stop _ _ _ _ t)
  exact (three_iff (stage_jacobi sym p b)).mp (u.stage_law sym p e b hb)

#print axioms TasakaFour.Column.Curvature.stage_error
#print axioms TasakaFour.Column.Curvature.LowThird.stage_law
#print axioms TasakaFour.Column.Curvature.EndPeak.column
end
end TasakaFour.Column.Curvature
