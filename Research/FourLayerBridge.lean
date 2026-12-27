import FourLayerProject
import FourLayerSites

/-! Six mixed readings control the first ten scalar coefficients.
All the constraints come from a single homogeneous solution. -/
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

def Start (k : ℕ) (g : Tri) : Prop :=
  ∀ i j, 0 < j → i+j < 4 → Mixed k g i j = 0

theorem four_zero (p : Grade k g) (h : Residue g) (l : 4 ≤ k)
    (v : Start k g) : Before k 4 g := by
  obtain ⟨n,w⟩ := Nat.exists_eq_add_of_le (show 3 ≤ k by omega)
  rw [add_comm] at w
  subst k
  have u := match_plain n v
  obtain ⟨a,b,c,d⟩ := project (by omega) p h (axisCoeffs g) u
  have z : axisCoeffs g = 0 := by
    funext r
    fin_cases r
    · exact a
    · exact b
    · exact c
    · exact d
  have e : plain n (axisCoeffs g) = 0 := by
    rw [z]
    funext t x y
    simp [plain,expansion]
  rw [e] at u
  simpa only [Pi.zero_apply,sub_zero] using u

theorem mixed_entry (w : Before k m g) (a : i+j=m) (b : 0 < j) (l : i+3*j ≤ k) :
    Mixed k g i j = entry g i j := by
  have z := w i 0 (by omega) (by omega)
  have e : basic (k-i) (entry g i 0) 0 1 = 0 := by
    funext x
    simp [basic,z]
  rw [Mixed,e,map_zero,sub_zero]

def Combined (k : ℕ) (g : Tri) : Prop :=
  Start k g ∧ ∀ i j, 4 ≤ i+j → Site k i j → entry g i j = 0

theorem combined_detect (p : Grade k g) (h : Residue g) (l : 4 ≤ k)
    (a : Combined k g) : g = 0 := by
  apply sparse_detect p h
  intro i j z
  rcases lt_or_ge (i+j) 4 with d|d
  · exact four_zero p h l a.1 i j d z.1
  exact a.2 i j d z

def Hit (k : ℕ) (g : Tri) (m : ℕ) : Prop :=
  ∃ i j, i+j = m ∧ i+3*j ≤ k ∧ entry g i j ≠ 0

theorem earliest (p : Grade k g) (h : Residue g) (ne : g ≠ 0) :
    ∃ m, 3*m ≤ 2*k+7 ∧ Before k m g ∧ Hit k g m := by
  classical
  obtain ⟨i,j,l,_,b,v⟩ := Elimination.witness p h ne
  have e : Hit k g (i+j) := ⟨i,j,rfl,b,v⟩
  have u : ∃ n, Hit k g n := ⟨i+j,e⟩
  have t := Nat.find_min' u e
  refine ⟨Nat.find u,by omega,?_,Nat.find_spec u⟩
  intro x y a d
  by_contra z
  exact Nat.find_min u a ⟨x,y,rfl,d,z⟩

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.four_zero
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.mixed_entry
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.combined_detect
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.earliest
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
