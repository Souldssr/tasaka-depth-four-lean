import FourAboveLast
import FourWedgeGap

/-! # The first two truncated Pascal sums vanish in a triangle -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset LinearMap
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
open Pascal
variable {h r : ℕ}
namespace Small

variable (g : Small n h G)
include g

theorem sparse_output {a b : ℕ} (ha : h ≤ a) (hb : h ≤ b) (hr : 3*h+2 ≤ r)
    (x y : ℕ) (e : x+y=r) : output (delta G) x y a b = 0 := by
  refine Series.wedge_gap (f:=fun x y => output (delta G) x y a b) hr ?_ ?_ ?_ x y e
  · intro i j
    rw [← g.two_delta,← g.two_delta,neg_sub]
  · intro i j _ hi hj
    rw [← g.two_delta,g.two_zero _ _ _ _ hj,g.two_zero _ _ _ _ hi,sub_zero]
  exact fun i j _ => g.period i j a b ha hb

theorem early (a b k : ℕ) (hn : 5*h+2+a+b ≤ n) (hk : k ≤ h) :
    row2 n h G a b k = 0 := by
  let x := n-(h+a)-(h+b)-k
  have hx : h < x := by unfold x; omega
  have e : h+a+(h+b)+x+k=n := by unfold x; omega
  have u := g.sparse_output (a:=h+b) (b:=h+a) (r:=x+k)
    (by omega) (by omega) (by omega) x k rfl
  rwa [← g.two_delta,g.two_zero _ _ _ _ hx,sub_zero,g.row2_eq _ _ _ _ hx.le e] at u

end Small
#print axioms TasakaFour.Column.Curvature.Small.sparse_output
#print axioms TasakaFour.Column.Curvature.Small.early
end
end TasakaFour.Column.Curvature
