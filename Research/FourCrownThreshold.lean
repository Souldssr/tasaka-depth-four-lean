import FourCrownTenth

/-! A necessary directional change on a fixed real ellipsoid. No bound
on the dimension of a weight space is used. -/
namespace TasakaFour.EvenRows.Graph
noncomputable section
open Finset BrownThree Slots
variable {n : ℕ} {v : Rows n}

open EdgeOrder EdgeOrder.Probe

def Excursion (g : Tri) : Prop :=
  ∃ t x y : ℝ, radius t x y = 46 ∧ 0 < ‖g t x y‖ ∧
    (9/10:ℝ) * ‖g t x y‖ < ‖g t x y - g 2 4 (-1)‖

theorem excursion_of_high {k : ℕ} {g : Tri}
    (l : 11 ≤ k) (p : Grade k g) (h : Residue g) (ne : g ≠ 0) : Excursion g := by
  obtain ⟨t,x,y,e,z,b⟩ := sphere_contraction p h ne
  refine ⟨t,x,y,e,z,?_⟩
  have a := mul_lt_mul_of_pos_right (rate_tenth l) z
  linarith only [b,a,norm_le_norm_sub_add (g t x y) (g 2 4 (-1))]

def SphereFailure : Prop :=
  ∃ k ≥ 11, ∃ g, Grade k g ∧ Residue g ∧ Excursion g ∧
    (∀ j ≤ 5, ∀ m (f : Tri), Grade j f → g ≠ timesQ m f)

theorem sphere_of_high (h : HighFailure) : SphereFailure := by
  obtain ⟨k,g,_,p,q,w,t,x,y,z,_⟩ := h
  have ne : g ≠ 0 := by intro e; exact z (by rw [e]; rfl)
  have l : 11 ≤ k := by
    by_contra! b
    exact ne (noResidue_ten (by omega) g p q)
  exact ⟨k,l,g,p,q,excursion_of_high l p q ne,w⟩

theorem iso_sphere (h : ¬TasakaSpec.IsomorphismAt (2*n+12)) :
    (∃ v : Rows n, Primitive v ∧ C₄ n v = 0 ∧ ¬Matched v) ∨ SphereFailure :=
  (iso_high h).imp_right sphere_of_high

#print axioms TasakaFour.EvenRows.Graph.excursion_of_high
#print axioms TasakaFour.EvenRows.Graph.sphere_of_high
#print axioms TasakaFour.EvenRows.Graph.iso_sphere
end
end TasakaFour.EvenRows.Graph
