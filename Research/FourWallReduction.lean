import FourWallCriterion
import FourWallTriangle

/-! A local reformulation for a homogeneous grade. Uniform smallness
of the cross difference does not imply the vanishing required here. -/
namespace TasakaFour.EvenRows.Graph
noncomputable section
open Finset BrownThree Slots
variable {n : ℕ} {v : Rows n}

open EdgeOrder EdgeOrder.Probe

def TriangleTest (k : ℕ) : Prop :=
  ∀ g, Grade k g → Residue g → ∃ ε : ℝ, 0 < ε ∧
    ∀ u v : ℝ, 0 < u → u < v → v < ε → Wall.cross (dress g) u v = 0

theorem noResidue_iff_triangle (k : ℕ) : NoResidue k ↔ TriangleTest k := by
  constructor
  · intro h g p q
    rw [h g p q]
    refine ⟨1,by norm_num,?_⟩
    intro u v _ _ _
    simp [Wall.cross,Wall.response,eight,four,dress]
  intro h g p q
  obtain ⟨ε,a,e⟩ := h g p q
  have z : Leader (dress g) := (leader_quotient _).mpr ⟨g,q,rfl⟩
  have v := Wall.recover_cross z (Drift.dressed_scale p) a e
  funext t x y
  exact cancel_shell p.poly (fun u w s => by change dress g u w s = 0; rw [v]; rfl) t x y

theorem double_of_triangle (h : ∀ k, 25 ≤ k → TriangleTest k) (n : ℕ) : DoubleTest n :=
  double_of_twenty_five (fun k e => (noResidue_iff_triangle k).mpr (h k e)) n

structure CenterTests (m : ℕ) (f : Tri) (M : ℝ) : Prop where
  coeff : ∃ (d : ℂ) (i : ℕ), extract (2*i+2) (Wall.response f d) ≠ 0
  skew : ∀ u v, Wall.cross f u v = -Wall.cross f v u
  center : ∀ ε : ℝ, 0 < ε → ε ≤ 1/16 →
    ∃ u ∈ Set.Ioo (0:ℝ) ε, ∃ d ∈ Set.Ioo (3:ℝ) (3+ε),
      0 < ‖Wall.response f d u‖ ∧ ‖Wall.response f d u‖ < 48^m*M/2000
  bound : ∀ u v : ℝ, 0 < u → u < v → v ≤ 1/16 → ‖Wall.cross f u v‖ ≤ 96*u*(32^m*M)
  triangle : ∀ ε : ℝ, 0 < ε → ε ≤ 1/16 →
    ∃ u v : ℝ, 0 < u ∧ u < v ∧ v < ε ∧ 0 < ‖Wall.cross f u v‖ ∧
      ‖Wall.cross f u v‖ < 42^m*M/4000000

theorem center_tests {m : ℕ} {f : Tri} {M : ℝ} (h : Leader f) (p : Drift.Scale m f)
    (z : Wall.Peak f M) (l : 63 ≤ m) : CenterTests m f M := by
  have ne : f ≠ 0 := by
    obtain ⟨t,x,y,_,e⟩ := z.attained
    intro b
    rw [b] at e
    simp only [Pi.zero_apply,norm_zero] at e
    exact z.positive.ne e
  refine ⟨?_,Wall.cross_skew h,fun _ => Wall.local_signal h p z l ne,
    fun _ _ => Wall.triangle_bound h p z,fun _ => Wall.triangle_signal h p z ne l⟩
  by_contra! b
  exact ne (Wall.recover_coeff h p b)

def TriangleFailure : Prop :=
  ∃ k ≥ 25, ∃ g : Tri, Grade k g ∧ Residue g ∧ Excursion g ∧
    (∀ j ≤ 5, ∀ m (f : Tri), Grade j f → g ≠ timesQ m f) ∧
    (∃ M B, Restrictions k g M B) ∧ ∃ P M, WallTests (2*k+13) (dress g) P M ∧
    CenterTests (2*k+13) (dress g) M

theorem triangle_of_boundary (h : BoundaryFailure) : TriangleFailure := by
  obtain ⟨k,l,g,p,q,e,w,z,P,M,a⟩ := h
  have v : Leader (dress g) := (leader_quotient _).mpr ⟨g,q,rfl⟩
  exact ⟨k,l,g,p,q,e,w,z,P,M,a,center_tests v (Drift.dressed_scale p) a.wall (by omega)⟩

theorem iso_triangle (h : ¬TasakaSpec.IsomorphismAt (2*n+12)) :
    (∃ v : Rows n, Primitive v ∧ C₄ n v = 0 ∧ ¬Matched v) ∨ TriangleFailure :=
  (iso_boundary h).imp_right triangle_of_boundary

#print axioms TasakaFour.EvenRows.Graph.noResidue_iff_triangle
#print axioms TasakaFour.EvenRows.Graph.double_of_triangle
#print axioms TasakaFour.EvenRows.Graph.center_tests
#print axioms TasakaFour.EvenRows.Graph.triangle_of_boundary
#print axioms TasakaFour.EvenRows.Graph.iso_triangle
end
end TasakaFour.EvenRows.Graph
