import FourDoubleSplit

/-! Two tests without a choice of complement. The first tests the symmetric
part in slots 3 and 4. The second tests exactly the double commutators. -/
namespace TasakaFour.EvenRows.Graph
noncomputable section
open Finset BrownThree Slots
variable {n : ℕ} {v : Rows n}

def TailTest (n : ℕ) : Prop :=
  ∀ v : Rows n, Primitive v → C₄ n v = 0 → Matched v

def DoubleTest (n : ℕ) : Prop :=
  ∀ v : Rows n, C₄ n (doubleRow v) = 0 → doubleRow v ∈ relations n

theorem subtract_matched (h : Primitive v) (z : C₄ n v = 0)
    (m : Matched v) (bad : v ∉ relations n) :
    ∃ r : Rows n, C₄ n (doubleRow r) = 0 ∧ doubleRow r ∉ relations n := by
  obtain ⟨a,r,p,_,rfl⟩ := matched_split h m
  have t : nest n a ∈ relations n := p.nest_mem.2
  have e : C₄ n (nest n a) = 0 := LinearMap.mem_ker.mp (relations_le n t)
  rw [map_add,e,zero_add] at z
  exact ⟨r,z,fun k => bad ((relations n).add_mem t k)⟩

theorem primitive_split (n : ℕ) : PrimitiveTest n ↔ TailTest n ∧ DoubleTest n := by
  constructor
  · intro h
    exact ⟨fun v p z => matched_of_period p (h v p z),
      fun v z => h _ (double_primitive v) z⟩
  rintro ⟨m,d⟩ v p z
  by_contra bad
  obtain ⟨r,e,w⟩ := subtract_matched p z (m _ p z) bad
  exact w (d r e)

theorem iso_split (n : ℕ) :
    TasakaSpec.IsomorphismAt (2*n+12) ↔ TailTest n ∧ DoubleTest n := by
  rw [TasakaSpec.iso_iff_brown,brown_iff_primitive,primitive_split]

theorem iso_failure (h : ¬TasakaSpec.IsomorphismAt (2*n+12)) :
    (∃ v : Rows n, Primitive v ∧ C₄ n v = 0 ∧ ¬Matched v) ∨ DirectionalFailure := by
  by_cases p : TailTest n
  · right
    have e : ¬DoubleTest n := fun d => h ((iso_split n).mpr ⟨p,d⟩)
    unfold DoubleTest at e
    push Not at e
    obtain ⟨r,z,w⟩ := e
    exact double_failure z w
  left
  unfold TailTest at p
  push Not at p
  exact p

#print axioms TasakaFour.EvenRows.Graph.iso_split
#print axioms TasakaFour.EvenRows.Graph.iso_failure
end
end TasakaFour.EvenRows.Graph
