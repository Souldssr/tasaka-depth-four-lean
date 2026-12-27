import FourMarkTies
import FourMarkFailure

/-! # Boundary identities at every level of the Lie functional -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {m : ℕ}

def sideSkew (f : Tensor) (m i j a : ℕ) : ℚ :=
  f i j m a - f j i m a - (f m i j a - f m j i a)

theorem all_shear (e : Equation n f) (b : Box n s f) (w : PairZero f)
    (m x y a : ℕ) : shear (face f m) x y a = boundary f m a x y - remain f m x y a := by
  change first (bracket f) x y m a = _
  rw [first_eq e b w,boundary,both_swap w]
  unfold both remain finalDiff backComm
  ring

theorem sideSkew_value (e : Equation n f) (b : Box n s f) (w : PairZero f)
    (m x y a : ℕ) : sideSkew f m x y a = face f m x y a - shear (face f m) x y a := by
  rw [all_shear e b w]
  unfold sideSkew face bracket frontComm backComm boundary both remain finalDiff
  ring

theorem balanced_iff_tri (e : Equation n f) (b : Box n s f) (w : PairZero f)
    (m : ℕ) : BalancedMark f m ↔ TriJac (n-m) (face f m) := by
  have h (i j k : ℕ) : sideSkew f m i j k =
      -(lowerSum (level (face f m) i) k j - lowerSum (level (face f m) j) k i) := by
    rw [sideSkew_value e b w,← neg_sub,shear_diff (P:=face f m) (bracket_jac f m)]
    rfl
  constructor
  · intro z
    refine ⟨?_,(bracket_jac f m).swap,(bracket_jac f m).cycle,?_⟩
    · intro i j k ne
      have := (bracket_bound b i j k m ne).1
      omega
    intro a x y _
    have t := h y x a
    rw [sideSkew,z,sub_self,eq_comm,neg_eq_zero] at t
    simpa only [lowerSum,level,mul_sub,sum_sub_distrib] using t
  intro z i j k
  apply sub_eq_zero.mp
  change sideSkew f m i j k = 0
  rw [h,z.move,sub_self,neg_zero]

theorem all_curve (e : Equation n f) (b : Box n s f) (w : PairZero f)
    (x y a m : ℕ) :
    wedge (boundary f m a) x y = curvature (face f m) x y a - curvature (face f a) x y m := by
  have h : boundary f m a = (fun i j => diffR f i j a m) - fun i j => diffR f i j m a := by
    funext i j
    rw [boundary,both_swap w]
    simp only [both,diffR,Pi.sub_apply]
    ring
  rw [h,wedge_sub,← side_eq e b w,← side_eq e b w,spin_side w (bracket_jac f),
    spin_side w (bracket_jac f)]
  change _ = spin (bracket f) x y a m - spin (bracket f) x y m a
  ring

#print axioms TasakaFour.Column.Curvature.all_shear
#print axioms TasakaFour.Column.Curvature.sideSkew_value
#print axioms TasakaFour.Column.Curvature.balanced_iff_tri
#print axioms TasakaFour.Column.Curvature.all_curve
end
end TasakaFour.Column.Curvature
