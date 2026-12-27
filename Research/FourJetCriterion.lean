import FourJetTrim
import FourJetCurve

/-! Invariant coefficient tests and restrictions on a common counterexample. -/
namespace TasakaFour.EvenRows.Graph
noncomputable section
open Finset BrownThree Slots
variable {n : ℕ} {v : Rows n}

open EdgeOrder EdgeOrder.Probe EdgeOrder.Probe.Elimination EdgeOrder.Probe.Elimination.Layer
variable {k : ℕ}

def JetTest (k : ℕ) : Prop :=
  ∀ A, Grade k (Jet.series k A) → Residue (Jet.series k A) → Jet.Test k A

def Short (k : ℕ) (A : Jet.Coeff) : Prop :=
  Jet.Small k A ∧ ∀ i j, 8 ≤ i+j → Site k i j → Elimination.entry (Jet.series k A) i j = 0

theorem noResidue_iff_jets (l : 9 ≤ k) : NoResidue k ↔ JetTest k := by
  obtain ⟨n,w⟩ := Nat.exists_eq_add_of_le l
  rw [add_comm] at w
  subst k
  constructor
  · intro z A p h
    have t : Before (n+9) (n+9+1) (Jet.series (n+9) A) := by
      intro i j _ _
      rw [z _ p h,entry_zero]
    have a := (Jet.before_iff _ _ _).mp t
    refine ⟨fun i j q _ => a i j (by omega) q,?_⟩
    intro i j q
    have b := q.2.2.1
    exact a i j (by omega) b
  intro t g p h
  obtain ⟨A,rfl⟩ := Jet.represent p
  exact Jet.detect p h (t A p h)

theorem double_of_jets (h : ∀ k, 25 ≤ k → JetTest k) (n : ℕ) : DoubleTest n :=
  double_of_twenty_five (fun k e => (noResidue_iff_jets (by omega)).mpr (h k e)) n

structure JetTests (k : ℕ) (A : Jet.Coeff) : Prop where
  layers : LayerTests k (Jet.series k A)
  origin_eq : Elimination.entry (Jet.series k A) 0 1 = Elimination.entry (Jet.series k A) 1 0 ↔
    Jet.obstruction (k-9) (Jet.trim A) = 0
  outside : ¬Jet.Thin k (Jet.series k A)
  high : ∃ i j, i+3*j ≤ k ∧ (Jet.Omit i j ∨ Jet.Tall k i j) ∧ A i j ≠ 0
  arc : ∃ M B, Restrictions k (Jet.series k A) M B ∧ Jet.ArcTest k (Jet.series k A) M

def JetFailure : Prop :=
  ∃ k ≥ 25, ∃ A, JetTests k A ∧ ¬Short k A

theorem jet_of_layer (h : LayerFailure) : JetFailure := by
  obtain ⟨k,d,g,t,_⟩ := h
  have ne : g ≠ 0 := by
    intro e
    apply t.outside
    rw [e]
    exact ⟨fun _ => 0,fun _ _ _ => by simp⟩
  obtain ⟨n,w⟩ := Nat.exists_eq_add_of_le (show 9 ≤ k by omega)
  rw [add_comm] at w
  subst k
  have p := t.reflected.grade
  have b := t.reflected.solution
  obtain ⟨A,rfl⟩ := Jet.represent p
  obtain ⟨M,B,r,_⟩ := t.localVariation
  refine ⟨_,d,A,⟨t,?_,fun u => ne (Jet.no_thin p b u),Jet.witness p b ne,
    ⟨M,B,r,Jet.local_bend p b ne r.quotient⟩⟩,fun v => ne (Jet.short_detect p b v.1 v.2)⟩
  rw [Nat.add_sub_cancel]
  exact Jet.iff16 (by omega) p b

theorem iso_jet (h : ¬TasakaSpec.IsomorphismAt (2*n+12)) :
    (∃ v : Rows n, Primitive v ∧ C₄ n v = 0 ∧ ¬Matched v) ∨ JetFailure :=
  (iso_layer h).imp_right jet_of_layer

theorem exclude_jet (h : ∀ k, 25 ≤ k → ∀ A, JetTests k A → Short k A) :
    ¬JetFailure := by
  rintro ⟨k,d,A,t,b⟩
  exact b (h k d A t)

#print axioms TasakaFour.EvenRows.Graph.noResidue_iff_jets
#print axioms TasakaFour.EvenRows.Graph.double_of_jets
#print axioms TasakaFour.EvenRows.Graph.jet_of_layer
#print axioms TasakaFour.EvenRows.Graph.iso_jet
#print axioms TasakaFour.EvenRows.Graph.exclude_jet
end
end TasakaFour.EvenRows.Graph
