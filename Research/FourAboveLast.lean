import FourLastLetter

/-! # The two inner slots above the last-letter bound -/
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

def LowThird (h : ℕ) (F : Tensor) : Prop := ∀ i j k a, h < k → F i j k a = 0

theorem LowThird.spin (u : LowThird h F) (x y a b : ℕ) (ha : h ≤ a) :
    Curvature.spin F x y a b = 0 := by
  unfold Curvature.spin curvature
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  have v (i j l : ℕ) : F i j (a+l+1) b = 0 := u _ _ _ _ (by omega)
  simp only [rotateThree,v,zero_add,mul_zero]

theorem LowThird.period (u : LowThird h F) (v : LowThird h (first F))
    (sym : ∀ x y a b, F x y a b = F x y b a)
    (p : ∀ b, Jacobi (fun x y z => F x y z b))
    (e : ClosedEq F) (x y a b : ℕ) (ha : h ≤ a) (hb : h ≤ b) :
    wedge (fun i j => output F i j a b) x y = 0 := by
  have stop (i j : ℕ) (hl : h < i) : Curvature.spin F x y j i = 0 := by
    have z (r t k : ℕ) : F r t k i = 0 := (sym _ _ _ _).trans (u _ _ _ _ hl)
    simp [Curvature.spin,curvature,rotateThree,z]
  have m : jump a b (side F x y) = 0 := by
    apply jump_vanish
    intro i j t
    rw [spin_side sym p,spin_side sym p,u.spin x y i j (by omega),stop i j (by omega)]
    ring
  rw [e,two,m,add_zero,spin_side sym p,u.spin _ _ _ _ hb,v.spin _ _ _ _ hb,
    v.spin _ _ _ _ ha,sub_zero,sub_zero]

namespace Small
variable (g : Small n h G)
include g

theorem low : LowThird h (delta G) := by
  intro i j k a t
  rw [g.last,delta,g.bound _ _ _ _ t,g.bound _ _ _ _ t,sub_zero]

theorem first_low : LowThird h (first (delta G)) := by
  intro i j k a t
  rw [← g.one_delta,g.one_zero _ _ _ _ t,g.one_zero _ _ _ _ t,sub_zero]

theorem period (x y a b : ℕ) (ha : h ≤ a) (hb : h ≤ b) :
    wedge (fun i j => output (delta G) i j a b) x y = 0 :=
  g.low.period g.first_low g.last g.jac (g.closed_iff.mpr g.nil) x y a b ha hb

end Small
#print axioms TasakaFour.Column.Curvature.LowThird.period
#print axioms TasakaFour.Column.Curvature.Small.period
end
end TasakaFour.Column.Curvature
