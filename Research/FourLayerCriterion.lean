import FourLayerJoint
import FourLayerOrigin

/-! Uniform layer tests and a common witness for the matrix obstruction,
including variation on levels of T,U close to the contraction arc. -/
namespace TasakaFour.EvenRows.Graph
noncomputable section
open Finset BrownThree Slots
variable {n : ℕ} {v : Rows n}

open EdgeOrder EdgeOrder.Probe EdgeOrder.Probe.Elimination EdgeOrder.Probe.Elimination.Layer
variable {k : ℕ} {g : Tri}

def LayerTest (k : ℕ) : Prop :=
  ∀ g, Grade k g → Residue g → Combined k g

theorem noResidue_iff_sparse (k : ℕ) :
    NoResidue k ↔ ∀ g, Grade k g → Residue g → Sparse k g := by
  constructor
  · intro a g p h i j _
    rw [a g p h,entry_zero]
  exact fun a g p h => sparse_detect p h (a g p h)

theorem noResidue_iff_layers (l : 4 ≤ k) : NoResidue k ↔ LayerTest k := by
  constructor
  · intro z g p h
    rw [z g p h]
    constructor
    · intro i j _ _
      have b : basic (k-i) 0 0 1 = 0 := by funext y; simp [basic]
      rw [Mixed,entry_zero,entry_zero,b,map_zero,sub_self]
    exact fun i j _ _ => entry_zero i j
  exact fun a g p h => combined_detect p h l (a g p h)

theorem noResidue_iff_mixed (l : 9 ≤ k) :
    NoResidue k ↔ ∀ g, Grade k g → Residue g → MixedTest k g := by
  constructor
  · intro z g p h
    rw [z g p h]
    exact tu_mixed ⟨fun _ => 0,fun _ _ _ => by simp⟩
  exact fun a g p h => mixed_detect p h l (a g p h)

theorem no_TU_all (p : Grade k g) (h : Residue g) (v : InTU k g) : g = 0 := by
  rcases le_or_gt 9 k with a|a
  · exact no_TU p h a v
  exact noResidue_ten (by omega) g p h

theorem double_of_layers (h : ∀ k, 25 ≤ k → LayerTest k) (n : ℕ) : DoubleTest n :=
  double_of_twenty_five (fun k e => (noResidue_iff_layers (by omega)).mpr (h k e)) n

structure LayerTests (k : ℕ) (g : Tri) : Prop where
  reflected : ReflectionTests k g
  origin : 6*(Elimination.entry g 0 1 - Elimination.entry g 1 0) =
    (4*(k:ℂ)^2+7*k+24)*Elimination.entry g 0 0
  first : ∃ m, 3*m ≤ 2*k+7 ∧ Before k m g ∧ Hit k g m ∧ moment g m = 0 ∧
    ∀ q, Odd q → Axis q (paired (leadBand m g)) →
      paired (leadBand m g) = 0 ∨ 4*q+10 ≤ 2*m+4
  mixed : ∃ i j, MixedSite k i j ∧ Mixed k g i j ≠ 0
  outside : ¬InTU k g
  localVariation : ∃ M B, Restrictions k g M B ∧ Variation k g M

def LayerFailure : Prop :=
  ∃ k ≥ 25, ∃ g, LayerTests k g ∧ ¬Combined k g

theorem layer_of_reflection (h : ReflectionFailure) : LayerFailure := by
  obtain ⟨k,d,g,t,i,j,_,_,_,e⟩ := h
  have ne : g ≠ 0 := by
    intro z
    rw [z] at e
    exact e (entry_zero i j)
  have p := t.grade
  have b := t.solution
  obtain ⟨m,a,u,w⟩ := earliest p b ne
  obtain ⟨M,B,y⟩ := t.joint
  have l : m ≤ k := by omega
  refine ⟨k,d,g,⟨t,first_relation p b (by omega),
    ⟨m,a,u,w,balance_moment p b l u,?_⟩,mixed_witness p b (by omega) ne,
    fun v => ne (no_TU_all p b v),⟨M,B,joint_variation p b (by omega) ne y⟩⟩,
    fun v => ne (combined_detect p b (by omega) v)⟩
  intro q o z
  rcases lt_or_ge (2*m+4) (4*q+10) with r|r
  · exact .inl (strict_layer p b l u z o r)
  exact .inr r

theorem iso_layer (h : ¬TasakaSpec.IsomorphismAt (2*n+12)) :
    (∃ v : Rows n, Primitive v ∧ C₄ n v = 0 ∧ ¬Matched v) ∨ LayerFailure :=
  (iso_reflection h).imp_right layer_of_reflection

theorem exclude_layer (h : ∀ k, 25 ≤ k → ∀ g, LayerTests k g → Combined k g) :
    ¬LayerFailure := by
  rintro ⟨k,d,g,t,b⟩
  exact b (h k d g t)

#print axioms TasakaFour.EvenRows.Graph.noResidue_iff_sparse
#print axioms TasakaFour.EvenRows.Graph.noResidue_iff_layers
#print axioms TasakaFour.EvenRows.Graph.noResidue_iff_mixed
#print axioms TasakaFour.EvenRows.Graph.no_TU_all
#print axioms TasakaFour.EvenRows.Graph.double_of_layers
#print axioms TasakaFour.EvenRows.Graph.layer_of_reflection
#print axioms TasakaFour.EvenRows.Graph.iso_layer
#print axioms TasakaFour.EvenRows.Graph.exclude_layer
end
end TasakaFour.EvenRows.Graph
