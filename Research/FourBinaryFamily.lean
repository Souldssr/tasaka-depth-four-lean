import FourSimpleFace

/-! # A binary family that is alternating in the first two indices -/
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

theorem two_opposite {g : Slice} (e : ∀ i j, two g i j = 0)
    (h : ∀ i j, g i (j+1) = -g j (i+1)) (i j : ℕ) : g i j = 0 := by
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    cases j with
    | zero => exact two_second_low e (l:=0) (by intro a _ u; omega) 0 i le_rfl
    | succ j =>
      have t := two_lead e (l:=i) (fun a b ha => ih a ha b) j
      have k : bin (i+1) i + 1 ≠ 0 := by have := bin_next_gt i; linarith
      exact (mul_eq_zero.mp (show (bin (i+1) i+1)*g i (j+1)=0 by
        linear_combination h i j - t)).resolve_left k

theorem two_family (e : ∀ x i j, two (P x) i j = 0)
    (h : ∀ x y a, P x y a = -P y x a) : ∀ x y a, P x y a = 0 := by
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    apply two_opposite (e l)
    intro x y
    have m (i j : ℕ) : P i j (l+1) = -(bin (l+1) l * P l i (j+1)) := by
      rw [two_lead (e i) (l:=l) (by
        intro a b ha
        rw [h,ih a ha,neg_zero]) j,h i l,mul_neg]
    have t := h x y (l+1)
    rw [m,m,neg_neg] at t
    apply mul_left_cancel₀ (adjacent_ne l)
    rw [mul_neg]
    linear_combination -t

theorem SimpleFace.without_third (p : SimpleFace f m)
    (z : ∀ x y t, f x y m t = 0) (i j k : ℕ) :
    f m i j k = 0 ∧ f i m j k = 0 := by
  have u (x y t : ℕ) : f m x y t = 0 := by
    apply p.triple.first _ x y t
    intro x y t
    have h := p.across x y t
    have v := p.across y x t
    rw [z] at h v
    linarith
  have v : ∀ x y t, transit f m x y t = 0 := by
    apply two_family p.lines
    intro x y t
    have a := p.across x y t
    rw [z,u] at a
    linarith
  have t := v i j k
  rw [transit,u,sub_zero] at t
  exact ⟨u i j k,t⟩

theorem SimpleFace.stopped (p : SimpleFace f m) (z : ∀ x y t, f x y m t = 0)
    (i j k : ℕ) : f i j k m = -outside f m k j i := by
  rw [p.tail,z,transit,(p.without_third z k i j).2,(p.without_third z k i j).1]
  ring

#print axioms TasakaFour.Column.Curvature.two_family
#print axioms TasakaFour.Column.Curvature.SimpleFace.without_third
#print axioms TasakaFour.Column.Curvature.SimpleFace.stopped
end
end TasakaFour.Column.Curvature
