import FourJetUnit
import FourJetPoints
import FourJetPerturb

/-! Prescribe any fixed initial coefficient data and finitely many zero samples. Double reflection guarantees that the full equation still fails for a suitable choice. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

namespace Layer
variable {k n a b i : ℕ}

namespace Jet

theorem screen_values (ps : List Spot) (g : Tri) (p : Spot)
    (u : p ∈ ps) (a : p.1 ≠ 0) :
    atPt (fun t x y => screen ps t x y * g t x y) p = 0 := by
  have w : p ∈ nonAxial ps := List.mem_filter.mpr ⟨u,decide_eq_true a⟩
  have v : lines (nonAxial ps) 1 p.1 p.2.1 p.2.2 = 0 := lines_hit w _
  simp [atPt,screen,v]

theorem realize (ps : List Spot) (target : Coeff)
    (a : 3*m+ps.length ≤ k) (b : 14+2*ps.length ≤ k) :
    ∃ g : Tri, Grade k g ∧ ¬ Residue g ∧ (∀ x y, g (x+y) x y = 0) ∧
      (∀ i j, i+j < m → entry g i j = target i j) ∧ Off (dress g) ps ∧
      ∀ p ∈ ps, p.1 ≠ 0 → atPt g p = 0 := by
  have w : (nonAxial ps).length ≤ ps.length := List.length_filter_le _ _
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (show 3+(nonAxial ps).length ≤ k by omega)
  subst k
  have u := screen_grade ps
  have v := screen_unit ps
  obtain ⟨g,l,y⟩ := unit_lift (m:=m) (r:=r) u v (by omega) target
  obtain ⟨f,s,t,j⟩ := perturb (m:=m) u v (by omega) (by omega) l
  exact ⟨_,grade_mul u s,t,screen_ridge ps f,fun i b z => (j i b z).trans (y i b z),
    screen_off ps f,screen_values ps f⟩

theorem same_low {A B : Coeff}
    (e : ∀ i j, i+j < m → entry (series k B) i j = entry (series k A) i j) :
    ∀ i j, i+j < m → i+3*j ≤ k → B i j = A i j := by
  let C : Coeff := fun i j => B i j-A i j
  have z : series k C = fun t x y => series k B t x y-series k A t x y := by
    funext t x y
    simp only [C,series,mul_sub,sum_sub_distrib]
  have a : Before k m (series k C) := by
    intro i j l _
    have d : row (series k C) i = fun y =>
        row (series k B) i y - row (series k A) i y := by
      rw [z]
      funext y
      exact read_minus _ _ _
    rw [entry,d,read_minus]
    exact sub_eq_zero.mpr (e i j l)
  exact fun i j l w => sub_eq_zero.mp ((before_iff _ _ _).mp a i j l w)

theorem any_samples (ps : List Spot) (target : Coeff)
    (a : 3*m+48*ps.length ≤ k) (b : 14+96*ps.length ≤ k) :
    ∃ g : Tri, Grade k g ∧ ¬ Residue g ∧ (∀ x y, g (x+y) x y = 0) ∧
      (∀ i j, i+j < m → entry g i j = target i j) ∧
      ∀ p ∈ ps, balance (lead (dress g)) p.1 p.2.1 p.2.2 = 0 := by
  obtain ⟨g,q,h,y,r,s,_⟩ := realize (k:=k) (m:=m) (covers ps) target
    (by rw [count_pts]; exact a) (by rw [count_pts]; omega)
  exact ⟨g,q,h,y,r,off_sample s⟩

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.screen_values
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.realize
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.same_low
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.any_samples
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
