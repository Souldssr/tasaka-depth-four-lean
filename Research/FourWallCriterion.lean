import FourWallIntervals
import FourJointCriterion
import FourJointFortyTwo
import FourJointFortyFour
import FourJointFortySix
import FourJointFortyEight

/-! A failure of the double test now needs a nonzero homogeneous
quotient of degree at least 50. Both compact bounds concern the same
dressed function. No location of its maximum is assumed. -/
namespace TasakaFour.EvenRows.Graph
noncomputable section
open Finset BrownThree Slots
variable {n : ℕ} {v : Rows n}

open EdgeOrder EdgeOrder.Probe

theorem noResidue_twentyFour {k : ℕ} (l : k ≤ 24) : NoResidue k := by
  by_cases e : k ≤ 20
  · exact noResidue_twenty e
  have u : 21 ≤ k := by omega
  intro g b h
  interval_cases k
  · exact D21.kill b h
  · exact D22.kill b h
  · exact D23.kill b h
  · exact D24.kill b h

theorem order_fifty {g : Tri} (h : Residue g) {d : ℕ} (l : d < 50) :
    part d g = 0 := by
  rcases Nat.even_or_odd d with ⟨j,rfl⟩|o
  · rw [← two_mul]
    exact noResidue_twentyFour (by omega : j ≤ 24) _ (part_grade h _) (part_residue h _)
  funext t x y
  have e := part_scale h.poly d (-1) t x y
  have v := part_inv h.toInvariant d
  rw [neg_one_mul,neg_one_mul,neg_one_mul,v.even,v.flip,o.neg_one_pow,neg_one_mul] at e
  change part d g t x y = 0
  linear_combination e/2

theorem double_of_twenty_five (h : ∀ k, 25 ≤ k → NoResidue k) (n : ℕ) : DoubleTest n := by
  apply double_of_twenty_one _ n
  intro k _
  rcases Nat.lt_or_ge k 25 with l|l
  · exact noResidue_twentyFour (by omega)
  exact h k l

structure WallTests (m : ℕ) (f : Tri) (P M : ℝ) : Prop where
  perimeter : Perimeter.Peak f P
  wall : Wall.Peak f M
  sector : ∀ b c d H : ℝ, 0 ≤ b → b ≤ c → 0 ≤ d → 0 < H →
    2*c+b ≤ H → 2*c+d ≤ H → 2*b+c+d ≤ H →
    (c-b)*‖f (b+c) c (-d)‖ ≤ (9*b+15*c)*H^m*P
  estimate : ∀ b c r L : ℝ, Wall.Sector b c r L →
    ‖f ((1+r)/2:ℝ) r (-1)‖ ≤ Wall.cost m b c L * (L^m*M)
  endpoints : Wall.Small f m M 0 ∧ Wall.Small f m M 1
  exclude : ∀ j : ℕ, 1 ≤ j → 63*j ≤ m → ∀ r : ℝ, Wall.Away j r → Wall.Small f m M r
  locate : ∀ j : ℕ, 1 ≤ j → 63*j ≤ m → ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ¬Wall.Small f m M r →
    (0 < r ∧ (j:ℝ)*r < 2/15) ∨
    (j:ℝ)*|3*r-1| < 12/79 ∨ (r < 1 ∧ (j:ℝ)*(1-r) < 2/5)

theorem wall_tests {k : ℕ} {g : Tri} (p : Grade k g) (q : Residue g) (ne : g ≠ 0) :
    ∃ P M, WallTests (2*k+13) (dress g) P M := by
  have a := Drift.dressed_scale p
  have h : Leader (dress g) := (leader_quotient _).mpr ⟨g,q,rfl⟩
  have nz : dress g ≠ 0 := by
    intro w
    apply ne
    funext t x y
    exact cancel_shell p.poly (fun u v s => by change dress g u v s = 0; rw [w]; rfl) t x y
  obtain ⟨P,z⟩ := Perimeter.exists_peak a h.poly nz
  obtain ⟨M,e⟩ := Wall.exists_peak a h.poly nz
  exact ⟨P,M,z,e,fun _ _ _ _ => Perimeter.contract h a z,
    fun _ _ _ _ => Wall.bound h a e,Wall.endpoints h e _,
    fun _ s u _ => Wall.intervals h a e s u,fun _ s u _ => Wall.locate h a e s u⟩

def BoundaryFailure : Prop :=
  ∃ k ≥ 25, ∃ g : Tri, Grade k g ∧ Residue g ∧ Excursion g ∧
    (∀ j ≤ 5, ∀ m (f : Tri), Grade j f → g ≠ timesQ m f) ∧
    (∃ M B, Restrictions k g M B) ∧ ∃ P M, WallTests (2*k+13) (dress g) P M

theorem boundary_of_network (h : NetworkFailure) : BoundaryFailure := by
  obtain ⟨k,_,g,p,q,e,w,z⟩ := h
  have ne : g ≠ 0 := by
    obtain ⟨t,x,y,_,u,_⟩ := e
    intro b
    rw [b] at u
    simp at u
  have l : 25 ≤ k := by
    by_contra! b
    exact ne (noResidue_twentyFour (by omega) g p q)
  exact ⟨k,l,g,p,q,e,w,z,wall_tests p q ne⟩

theorem boundary_of_double_failure (bad : ¬DoubleTest n) : BoundaryFailure :=
  boundary_of_network (network_of_double_failure bad)

theorem iso_boundary (h : ¬TasakaSpec.IsomorphismAt (2*n+12)) :
    (∃ v : Rows n, Primitive v ∧ C₄ n v = 0 ∧ ¬Matched v) ∨ BoundaryFailure :=
  (iso_network h).imp_right boundary_of_network

#print axioms TasakaFour.EvenRows.Graph.noResidue_twentyFour
#print axioms TasakaFour.EvenRows.Graph.order_fifty
#print axioms TasakaFour.EvenRows.Graph.double_of_twenty_five
#print axioms TasakaFour.EvenRows.Graph.wall_tests
#print axioms TasakaFour.EvenRows.Graph.boundary_of_network
#print axioms TasakaFour.EvenRows.Graph.boundary_of_double_failure
#print axioms TasakaFour.EvenRows.Graph.iso_boundary
end
end TasakaFour.EvenRows.Graph
