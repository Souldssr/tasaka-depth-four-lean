import FourHeadAlternative

/-! # A pair of period conditions valid even when the last maximum is tied -/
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

def remain (f : Tensor) (m i j k : ℕ) : ℚ :=
  f k i j m - f k j i m - finalDiff f m i j k

theorem wedge_sub (g u : Slice) (a t : ℕ) :
    wedge (g-u) a t = wedge g a t - wedge u a t := by
  simp only [wedge,Pi.sub_apply,lowerSum,mul_sub,sum_sub_distrib]
  ring

section
variable (e : Equation n f) (b : Box n m f) (w : PairZero f)
include e b w

theorem marked_shear (x y a : ℕ) :
    shear (face f m) x y a = boundary f m a x y - remain f m x y a := by
  have t := shear_diff (P:=face f m) (bracket_jac f m) x y a
  have j : shear (face f m) x y a - face f m x y a =
      middleFace f m x y a - middleFace f m y x a := by
    rw [middle_sum e b w,middle_sum e b w,t]
    unfold level
    ring
  unfold middleFace face bracket frontComm backComm at j
  unfold boundary both remain finalDiff face bracket frontComm backComm
  linear_combination j

theorem face_node_iff :
    Node (face f m) ↔ (∀ i j k, wedge (boundary f m k) i j = 0) ∧
      (∀ i j k, wedge (level (remain f m) k) i j = 0) := by
  have h (k : ℕ) : level (shear (face f m)) k =
      boundary f m k - level (remain f m) k := by
    funext x y
    exact marked_shear e b w x y k
  constructor
  · intro p
    have a (i j k : ℕ) : wedge (boundary f m k) i j = 0 :=
      (boundary_curve e b w i j k).trans (p.curve i j k)
    refine ⟨a,fun i j k => ?_⟩
    have u := p.period i j k
    rwa [h,wedge_sub,a,zero_sub,neg_eq_zero] at u
  rintro ⟨p,q⟩
  refine ⟨bracket_jac f m,fun i j k => ?_,fun i j k => ?_⟩
  · rw [← boundary_curve e b w,p]
  rw [h,wedge_sub,p,q,sub_zero]

theorem face_alternatives
    (h : ∀ i j k, wedge (boundary f m k) i j = 0)
    (r : ∀ i j k, wedge (level (remain f m) k) i j = 0)
    (v : ∃ i j k, face f m i j k ≠ 0) :
    (n=m+3 ∧ face f m 0 3 0 ≠ 0) ∨ (m+4 ≤ n ∧ Hollow (n-m) (interior (face f m)) ∧
      ∃ i j k, interior (face f m) i j k ≠ 0) := by
  have wt (i j k : ℕ) (t : face f m i j k ≠ 0) : i+j+k=n-m := by
    have z := bracket_bound b i j k m t
    omega
  rcases ((face_node_iff e b w).mpr ⟨h,r⟩).axis_or_interior wt v with ⟨s,z⟩|⟨s,y⟩
  · exact Or.inl ⟨by omega,z⟩
  exact Or.inr ⟨by omega,y⟩

end

#print axioms TasakaFour.Column.Curvature.marked_shear
#print axioms TasakaFour.Column.Curvature.face_node_iff
#print axioms TasakaFour.Column.Curvature.face_alternatives
end
end TasakaFour.Column.Curvature
