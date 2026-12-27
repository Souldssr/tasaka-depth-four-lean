import FourJetOrigin

/-! Any prescribed remainder admits a unique completion in the sixteen chosen columns. -/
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

abbrev Array16 := Fin 16 → ℂ

def extend (x : Array16) (i : ℕ) := if w : i < 16 then x ⟨i,w⟩ else 0

def operator (n : ℕ) : Array16 →ₗ[ℂ] Array16 where
  toFun x l := ∑ j ∈ range 16, horner (matrix l.val j) (n:ℂ) * extend x j
  map_add' a b := by
    funext l
    rw [Pi.add_apply,← sum_add_distrib]
    apply sum_congr rfl
    intro j t
    simp only [extend,dite_eq_left (mem_range.mp t),Pi.add_apply,mul_add]
  map_smul' z a := by
    funext l
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro j t
    simp only [extend,dite_eq_left (mem_range.mp t),Pi.smul_apply,smul_eq_mul,mul_left_comm z]

theorem operator_bijective (n : ℕ) : Function.Bijective (operator n) := by
  have a : Function.Injective (operator n) := by
    rw [injective_iff_map_eq_zero]
    intro x v
    have h : Solves matrix n (extend x) := fun l t => congrFun v ⟨l,t⟩
    funext i
    have z := eliminate h i.val i.isLt
    rw [extend,dite_eq_left i.isLt] at z
    exact z
  exact ⟨a,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=operator n) rfl).mp a⟩

def slot (i j : ℕ) := if j=2 then 15 else if j=0 then 2*i-1 else 2*i+2
theorem slot_id (i : ℕ) (a : i < 16) : slot (mi i) (vj i) = i := by
  interval_cases i <;> decide

def fill (A : Coeff) (x : Array16) : Coeff :=
  fun i j => if i+j < 8 ∧ (j ≤ 1 ∨ (i=0 ∧ j=2)) then extend x (slot i j) else A i j

theorem fill_select (A : Coeff) (x : Array16) (i : ℕ) (a : i < 16) :
    select (fill A x) i = extend x i := by
  rw [select,fill,ite_eq_left (show mi i+vj i < 8 ∧ (vj i ≤ 1 ∨ (mi i=0 ∧ vj i=2)) from pick_of a),slot_id i a]

theorem fill_rest (A : Coeff) (x : Array16) : rest (fill A x) = rest A := by
  funext i j
  unfold rest
  split
  · rename_i e
    unfold Omit at e
    rw [fill,ite_eq_right (by omega)]
  rfl

def Pass (n : ℕ) (A : Coeff) : Prop := ∀ l < 16, reading n l A = 0

theorem complete_iff (n : ℕ) (A : Coeff) (x : Array16) :
    Pass n (fill A x) ↔ operator n x = fun l => -reading n l.val (rest A) := by
  have w (l : Fin 16) : reading n l.val (fill A x) =
      reading n l.val (rest A) + operator n x l := by
    rw [split_reading _ _ _ l.isLt,fill_rest]
    refine congrArg (fun z : ℂ => reading n l.val (rest A) + z) ?_
    change _ = ∑ j ∈ range 16, horner (matrix l.val j) (n:ℂ) * extend x j
    apply sum_congr rfl
    intro j t
    rw [fill_select _ _ _ (mem_range.mp t)]
  constructor
  · intro h
    funext l
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm,← w l,h _ l.isLt])
  intro h l t
  rw [w ⟨l,t⟩,h]
  exact add_neg_cancel _

theorem complete (n : ℕ) (A : Coeff) : ∃! x, Pass n (fill A x) := by
  obtain ⟨x,e⟩ := (operator_bijective n).surjective (fun l => -reading n l.val (rest A))
  exact ⟨x,(complete_iff _ _ _).mpr e,fun y h => (operator_bijective n).injective
    (((complete_iff _ _ _).mp h).trans e.symm)⟩

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.operator_bijective
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.fill_rest
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.complete_iff
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.complete
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
