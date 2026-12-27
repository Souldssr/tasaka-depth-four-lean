import FourJetLate
import FourJetOrigin

/-! Second and higher powers of V alone detect all solutions. The pure
V squared column (i,j)=(0,2) is not needed. -/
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

variable {A : Coeff}

def Tall (k i j : ℕ) : Prop :=
  8 ≤ i+j ∧ 2 ≤ j ∧ i+3*j ≤ k ∧ 3*(i+j) ≤ 2*k+7 ∧ i ≤ 3*j+7

def Test (k : ℕ) (A : Coeff) := Small k A ∧ ∀ i j, Tall k i j → A i j = 0

theorem late_detect (p : Grade k g) (h : Residue g) (v : Before k 8 g)
    (w : ∀ m, 8 ≤ m → Before k m g → ∀ i j, i+j=m → Tall k i j → entry g i j = 0) :
    g = 0 := by
  by_contra z
  obtain ⟨m,d,u,i,j,e,b,c⟩ := earliest p h z
  have lo : 8 ≤ m := by
    by_contra! a
    exact c (v _ _ (by omega) b)
  have l : m ≤ k := by omega
  have zero (r : ℕ) (s : r+2 ≤ m) (t : 4*r ≤ 3*m+7) :
      entry g r (m-r) = 0 := by
    rcases le_or_gt (r+3*(m-r)) k with y|y
    · exact w m lo u _ _ (by omega) ⟨by omega,by omega,y,by omega,by omega⟩
    exact unavailable (filtered p u) (by omega) y
  have y : ∀ a ≤ m, entry g a (m-a) = 0 := by
    rcases le_or_gt m 11 with hi|hi
    · exact vanish_pair p h l u lo hi (fun a r => zero a r (by omega))
    exact t_bound p h l u (fun a _ b => zero a (by omega) b)
  exact c (by simpa only [show m-i=j by omega] using y i (by omega))

theorem detect (p : Grade (n+9) (series (n+9) A)) (h : Residue (series (n+9) A))
    (v : Test (n+9) A) : series (n+9) A = 0 := by
  apply late_detect p h (eight_layers h v.1)
  intro m _ u i j e b
  rw [layer_read ((before_iff _ _ _).mp u) e b.2.2.1]
  exact v.2 _ _ b

def Thin (k : ℕ) (g : Tri) : Prop :=
  ∃ A : Coeff, g = series k A ∧
    ∀ i j, i+3*j ≤ k → 2 ≤ j → (i ≠ 0 ∨ j ≠ 2) → A i j = 0

theorem no_thin (p : Grade k g) (h : Residue g) (t : Thin k g) : g = 0 := by
  obtain ⟨A,rfl,b⟩ := t
  rcases lt_or_ge k 9 with l|l
  · exact noResidue_ten (by omega) _ p h
  obtain ⟨n,w⟩ := Nat.exists_eq_add_of_le l
  rw [add_comm] at w
  subst k
  apply detect p h
  constructor
  · exact fun i j z a => b i j z a.2.1 a.2.2
  intro i j v
  obtain ⟨r,q,s,_⟩ := v
  exact b i j s q (by omega)

theorem witness (p : Grade (n+9) (series (n+9) A)) (h : Residue (series (n+9) A))
    (ne : series (n+9) A ≠ 0) :
    ∃ i j, i+3*j ≤ n+9 ∧ (Omit i j ∨ Tall (n+9) i j) ∧ A i j ≠ 0 := by
  by_contra! v
  exact ne (detect p h ⟨fun i j z q => v i j z (.inl q),
    fun i j q => v i j q.2.2.1 (.inr q)⟩)

theorem short_detect (p : Grade (n+9) (series (n+9) A)) (h : Residue (series (n+9) A))
    (s : Small (n+9) A)
    (v : ∀ i j, 8 ≤ i+j → Site (n+9) i j → entry (series (n+9) A) i j = 0) :
    series (n+9) A = 0 := by
  apply sparse_detect p h
  intro i j t
  rcases lt_or_ge (i+j) 8 with e|e
  · exact eight_layers h s i j e t.1
  exact v i j e t

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.late_detect
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.detect
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.no_thin
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.witness
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.short_detect
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
