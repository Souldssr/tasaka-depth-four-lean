import FourLastStage

/-! # Higher last indices determine the defect of the next stage -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {b : ℕ}

def Above (b : ℕ) (F G : Tensor) : Prop :=
  ∀ x y a d, b < d → F x y a d = G x y a d

theorem Above.stage (v : Above b F G) (i j k a : ℕ) (t : b < k) :
    first F i j k a = first G i j k a := by
  have h : (fun x y z => F x y z k) = (fun x y z => G x y z k) :=
    funext fun x => funext fun y => funext fun z => v x y z k t
  rw [first,first,h]

theorem high_spin (v : ∀ x y a d, b < a → F x y a d = G x y a d)
    (x y a d : ℕ) (t : b ≤ a) : spin F x y a d = spin G x y a d := by
  unfold spin curvature
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [rotateThree]
  rw [v _ _ _ _ (by omega),v _ _ _ _ (by omega),v _ _ _ _ (by omega)]

theorem Above.error (v : Above b F G)
    (f₁ : ∀ x y a d, F x y a d = F x y d a)
    (f₂ : ∀ d, Jacobi (fun x y z => F x y z d)) (f₃ : ClosedEq F)
    (g₁ : ∀ x y a d, G x y a d = G x y d a)
    (g₂ : ∀ d, Jacobi (fun x y z => G x y z d)) (g₃ : ClosedEq G)
    (x y a : ℕ) :
    threeDefect (Curvature.stage F b) x y a = threeDefect (Curvature.stage G b) x y a := by
  have l (i j r d : ℕ) (t : b < r) : F i j r d = G i j r d := by
    rw [f₁,g₁,v _ _ _ _ t]
  have m : jump a b (spin F x y) = jump a b (spin G x y) := by
    unfold jump
    apply sum_congr rfl
    intro i hi
    have u : b < a+b-i := by have := mem_range.mp hi; omega
    have w : (fun j k r => F j k r (a+b-i)) = (fun j k r => G j k r (a+b-i)) :=
      funext fun _ => funext fun _ => funext fun _ => v _ _ _ _ u
    have m : spin F x y i (a+b-i) = spin G x y i (a+b-i) := by rw [spin,spin,w]
    rw [high_spin l _ _ _ _ u.le,m]
  rw [stage_error f₁ f₂ f₃,stage_error g₁ g₂ g₃,high_spin l _ _ _ _ le_rfl,
    high_spin v.stage _ _ _ _ le_rfl,m]

#print axioms TasakaFour.Column.Curvature.Above.error
end
end TasakaFour.Column.Curvature
