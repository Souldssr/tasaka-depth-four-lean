import FourInteriorWidth
import FourWedgeGap
import FourPeriodCore

/-! # The highest inside slice cannot be supported in the two outer thirds -/
namespace TasakaFour.Column.Curvature
noncomputable section
open Finset
variable {n : ℕ} {q : Rows n} {f : Tensor}
open BrownThree Module
variable {s t : ℕ}
open FaceConditions Recovery
variable {P W : Triple.Form} {l : ℕ}
variable {F G : Tensor}
variable {A B C D m d r k : ℕ}
open Moments
variable {g : Slice}

def dropAxes (g : Slice) : Slice := fun i j =>
  g (i+1) (j+1) / (scale (i+1) * scale (j+1)) * (scale i * scale j)

theorem drop_axes_inj (g : Slice) (i j : ℕ) :
    dropAxes g i j = 0 ↔ g (i+1) (j+1) = 0 := by
  simp [dropAxes,scale_ne]

theorem drop_axes_wedge (sk : ∀ i j, g i j = -g j i)
    (e : ∀ x y, bin (x+1) x * lowerSum g (y+1) x =
      bin (y+1) y * lowerSum g (x+1) y) (z : g 0 (r+2) = 0) :
    ∀ i j, i+j=r → wedge (dropAxes g) i j = 0 := by
  have a (i j : ℕ) : dropAxes g i j = -dropAxes g j i := by
    rw [dropAxes,dropAxes,sk (i+1) (j+1)]
    ring
  have c : core r g = fun u => reflectPair (halves (dropAxes g)) u.val (r-u.val) := by
    funext u
    rw [core,reflectPair,reflectPair,halves_eq sk,halves_eq a,dropAxes]
    exact (mul_div_cancel_right₀ _ (mul_ne_zero (scale_ne _) (scale_ne _))).symm
  have w := LinearMap.mem_ker.mp (core_mem sk e z)
  rw [c] at w
  intro i j h
  have b := congrFun w (⟨i,by omega⟩ : Fin (r+1))
  rw [reflect_apply] at b
  change (two _ i (r-i) - two _ (r-i) i) / (scale i * scale (r-i)) = 0 at b
  rw [show r-i=j by omega,← wedge_two,show
    (fun x y => halves (dropAxes g) x y - halves (dropAxes g) y x) = dropAxes g from
    funext fun x => funext fun y => halves_eq a x y] at b
  exact (div_eq_zero_iff.mp b).resolve_right (mul_ne_zero (scale_ne _) (scale_ne _))

theorem Hollow.last_bound (p : Hollow s P)
    (z : ∀ i j k, m+1 < k → P i j k = 0)
    (i j : ℕ) (ne : P i j (m+1) ≠ 0) : s ≤ 4*(m+1) := by
  have wt := p.wt _ _ _ ne
  have b : ¬(i=0 ∨ j=0 ∨ m+1=0) := fun h => ne (p.axes _ _ _ h)
  by_contra! bad
  have sk (a b : ℕ) : level P (m+1) a b = -level P (m+1) b a := p.swap _ _ _
  have a (x y : ℕ) : dropAxes (level P (m+1)) x y = -dropAxes (level P (m+1)) y x := by
    rw [dropAxes,dropAxes,sk (x+1) (y+1)]
    ring
  apply ne
  rw [← show i-1+1=i by omega,← show j-1+1=j by omega]
  apply (drop_axes_inj (level P (m+1)) _ _).mp
  apply Series.wedge_gap (h:=m) (r:=i+j-2) (by omega) a _ (drop_axes_wedge sk
    (peak_period p.toJacobi p.curve z) (p.axes 0 _ _ (Or.inl rfl))) _ _ (by omega)
  intro x y _ hx hy
  rw [drop_axes_inj,level]
  have t := p.cycle (x+1) (y+1) (m+1)
  rwa [z (y+1) _ (x+1) (by omega),z _ _ (y+1) (by omega),add_zero,add_zero] at t

#print axioms TasakaFour.Column.Curvature.drop_axes_wedge
#print axioms TasakaFour.Column.Curvature.Hollow.last_bound
end
end TasakaFour.Column.Curvature
