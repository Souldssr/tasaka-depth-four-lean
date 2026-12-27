import FourJetTop

/-! The symmetric part of layer seven contributes zero to all sixteen readings.
Only fourteen lower coefficients and two differences affect the first pivot. -/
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

def edge (A : Coeff) : Coeff :=
  fun i j => if i+j=7 then A (min i j) (max i j) else 0

def trim (A : Coeff) : Coeff := fun i j => A i j - edge A i j

theorem edge_sym (A : Coeff) (i j : ℕ) : edge A i j = edge A j i := by
  rw [edge,edge,min_comm,max_comm,add_comm]

theorem edge_reading (b : 21 ≤ n+9) (A : Coeff) (l : ℕ) : reading n l (edge A) = 0 := by
  let f (i j : ℕ) := readMode n l i j * edge A i j
  have off (i j : ℕ) (h : i+j ≠ 7) : f i j = 0 := by simp only [f,edge,ite_eq_right h,mul_zero]
  have e : reading n l (edge A) = ∑ i ∈ range 8, f i (7-i) := by
    change (∑ i ∈ range (n+9+1), ∑ j ∈ range ((n+9-i)/3+1), f i j) = _
    rw [← sum_subset (show range 8 ⊆ range (n+9+1) from range_mono (by omega))
      (f:=fun i => ∑ j ∈ range ((n+9-i)/3+1), f i j) (by
        intro i _ g
        rw [mem_range] at g
        exact sum_eq_zero (fun j _ => off i j (by omega)))]
    apply sum_congr rfl
    intro i w
    rw [mem_range] at w
    apply sum_eq_single_of_mem (7-i) (mem_range.mpr (by omega))
    intro j _ v
    exact off i j (by omega)
  have h : (∑ i ∈ range 8, f i (7-i)) = -(∑ i ∈ range 8, f i (7-i)) := by
    conv_rhs => rw [← sum_range_reflect _ 8,← sum_neg_distrib]
    apply sum_congr rfl
    intro i z
    rw [mem_range] at z
    change f i (7-i) = - f (7-i) (7-(7-i))
    rw [show 7-(7-i)=i by omega]
    unfold f
    rw [swap (show i+(7-i)=7 by omega) (by omega) (by omega),edge_sym A i,neg_mul]
  rw [e]
  linear_combination h/2

theorem trim_reading (b : 21 ≤ n+9) (A : Coeff) (l : ℕ) :
    reading n l (trim A) = reading n l A := by
  have h : reading n l (trim A) = reading n l A - reading n l (edge A) := by
    simp only [reading,trim,mul_sub,sum_sub_distrib]
  rw [h,edge_reading b,sub_zero]

def Sixteen (A : Coeff) : Prop :=
  (∀ i j, i+j < 7 → 2 ≤ j → (i ≠ 0 ∨ j ≠ 2) → A i j = 0) ∧
    A 5 2 = A 2 5 ∧ A 4 3 = A 3 4

theorem small_trim (v : Sixteen A) : Small k (trim A) := by
  intro i j _ w
  obtain ⟨a,b,c⟩ := w
  unfold trim edge
  split
  · rename_i h
    rcases le_or_gt i j with l|l
    · rw [min_eq_left l,max_eq_right l,sub_self]
    rw [min_eq_right l.le,max_eq_left l.le]
    rcases (show i=5 ∧ j=2 ∨ i=4 ∧ j=3 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact sub_eq_zero.mpr v.2.1
    exact sub_eq_zero.mpr v.2.2
  rw [v.1 i j (by omega) b c,sub_self]

theorem seven_layers (b : 21 ≤ n+9) (h : Residue (series (n+9) A)) (v : Sixteen A) :
    Before (n+9) 7 (series (n+9) A) ∧ ∀ i j, i+j=7 → A i j=A j i := by
  have q : Small (n+9) (trim A) := small_trim v
  have r : Solves matrix n (select (trim A)) := by
    intro l hl
    have e := (trim_reading b A l).trans (zero_reading h l)
    rwa [split_reading _ _ _ hl,rem_zero q,zero_add] at e
  have t : Lower (n+9) 8 (trim A) := by
    intro i j l d
    by_cases e : Omit i j
    · exact q i j d e
    obtain ⟨a,w,rfl,rfl⟩ := locate (show Pick i j by unfold Pick; unfold Omit at e; omega)
    exact eliminate r a w
  constructor
  · apply (before_iff _ _ _).mpr
    intro i j l d
    have a := t _ _ (by omega : i+j<8) d
    rwa [trim,edge,ite_eq_right (by omega),sub_zero] at a
  intro i j e
  have a := t i j (by omega) (by omega)
  have d := t j i (by omega) (by omega)
  rw [trim,edge_sym] at a
  exact (sub_eq_zero.mp a).trans (sub_eq_zero.mp d).symm

theorem origin16 (b : 21 ≤ n+9) (h : Residue (series (n+9) A)) :
    diagonal n * A 0 0 + obstruction n (trim A) = 0 := by
  have v : A 0 0 = trim A 0 0 := by simp [trim,edge]
  rw [v,← collapse,obstruction,← sum_add_distrib]
  apply sum_eq_zero
  intro l u
  have e := (trim_reading b A l).trans (zero_reading h l)
  rw [split_reading _ _ _ (mem_range.mp u)] at e
  rw [← mul_add,add_comm,e,mul_zero]

theorem iff16 (b : 21 ≤ n+9) (p : Grade (n+9) (series (n+9) A))
    (h : Residue (series (n+9) A)) :
    entry (series (n+9) A) 0 1 = entry (series (n+9) A) 1 0 ↔ obstruction n (trim A) = 0 := by
  rw [← constant_iff p h (by omega),constant_read]
  have e := origin16 b h
  constructor
  · intro v; rwa [v,mul_zero,zero_add] at e
  intro v
  rw [v,add_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (first n).1

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.edge_reading
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.trim_reading
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.small_trim
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.seven_layers
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.origin16
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.iff16
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
