import FourReflectInjective
import FourReflectMirror
import FourWallReduction

/-! Exact coefficient criterion and restrictions on the same candidate
as in the joint contraction and the local triangle tests. -/
namespace TasakaFour.EvenRows.Graph
noncomputable section
open Finset BrownThree Slots
variable {n : ℕ} {v : Rows n}


open EdgeOrder EdgeOrder.Probe EdgeOrder.Probe.Elimination

def CoefficientTest (k : ℕ) : Prop :=
  ∀ g, Grade k g → Residue g → LowBlock k g

theorem noResidue_iff_coefficients (k : ℕ) : NoResidue k ↔ CoefficientTest k := by
  constructor
  · intro z g p h i _ j _ _
    have e : Elimination.row g i = 0 := by
      funext y
      rw [Elimination.row,z g p h]
      exact map_zero (extract (2*i))
    rw [Elimination.entry,e,map_zero]
  exact fun u g p h => detect p h (u g p h)

theorem double_of_coefficients (h : ∀ k, 25 ≤ k → CoefficientTest k) (n : ℕ) :
    DoubleTest n :=
  double_of_twenty_five (fun k e => (noResidue_iff_coefficients k).mpr (h k e)) n

structure ReflectionTests (k : ℕ) (g : Tri) : Prop where
  grade : Grade k g
  solution : Residue g
  sphere : Excursion g
  powers : ∀ j ≤ 5, ∀ m (f : Tri), Grade j f → g ≠ timesQ m f
  joint : ∃ M B, Restrictions k g M B
  boundary : ∃ P M, WallTests (2*k+13) (dress g) P M ∧ CenterTests (2*k+13) (dress g) M
  leading : ∃ j, Even j ∧ Top (dress g) (j+1) ∧
    MirrorBound (tip (dress g) (j+1)) (2*k+13-(j+1))

def ReflectionFailure : Prop :=
  ∃ k ≥ 25, ∃ g, ReflectionTests k g ∧
    ∃ i j, 2*i ≤ k+7 ∧ 10*j ≤ 3*k+7 ∧ i+3*j ≤ k ∧ Elimination.entry g i j ≠ 0

theorem reflection_of_triangle (h : TriangleFailure) : ReflectionFailure := by
  obtain ⟨k,d,g,p,q,e,w,z,P,M,a,b⟩ := h
  have u : Leader (dress g) := (leader_quotient _).mpr ⟨g,q,rfl⟩
  have ne : dress g ≠ 0 := by
    obtain ⟨t,x,y,_,l⟩ := a.wall.attained
    intro f
    rw [f] at l
    simp only [Pi.zero_apply,norm_zero] at l
    exact a.wall.positive.ne l
  have ng : g ≠ 0 := fun f => ne (by funext t x y; simp [f,dress])
  obtain ⟨j,l,c⟩ := has_top u.frame ne
  exact ⟨k,d,g,⟨p,q,e,w,z,⟨P,M,a,b⟩,⟨j,l,c,mirror_top u (Drift.dressed_scale p) l c⟩⟩,
    Elimination.witness p q ng⟩

theorem iso_reflection (h : ¬TasakaSpec.IsomorphismAt (2*n+12)) :
    (∃ v : Rows n, Primitive v ∧ C₄ n v = 0 ∧ ¬Matched v) ∨ ReflectionFailure :=
  (iso_triangle h).imp_right reflection_of_triangle

theorem exclude_reflection (h : ∀ k, 25 ≤ k → ∀ g, ReflectionTests k g → LowBlock k g) :
    ¬ReflectionFailure := by
  rintro ⟨k,d,g,t,i,j,l,m,r,n⟩
  exact n (h k d g t i l j m r)

#print axioms TasakaFour.EvenRows.Graph.noResidue_iff_coefficients
#print axioms TasakaFour.EvenRows.Graph.double_of_coefficients
#print axioms TasakaFour.EvenRows.Graph.reflection_of_triangle
#print axioms TasakaFour.EvenRows.Graph.iso_reflection
#print axioms TasakaFour.EvenRows.Graph.exclude_reflection
end
end TasakaFour.EvenRows.Graph
