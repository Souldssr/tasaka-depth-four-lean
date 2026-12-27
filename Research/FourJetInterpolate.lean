import FourJetAdjust

/-! Prescribe values away from the paired boundary without changing the lower layers, for any finite list of distinct ratios. -/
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

def Separate : List Spot → Prop
  | [] => True
  | p::ps => p.1 ≠ 0 ∧ atPt barrier p ≠ 0 ∧ (∀ a ∈ ps, atPt (line a) p ≠ 0) ∧ Separate ps

theorem change_at {p : Spot} {ps : List Spot} (e : Separate (p::ps))
    (h : m+3+ps.length ≤ k) (z : ℂ) :
    ∃ A, Lower k m A ∧ (∀ x y, series k A (x+y) x y = 0) ∧
      (∀ q ∈ ps, atPt (series k A) q = 0) ∧ atPt (series k A) p = z := by
  rw [Separate] at e
  obtain ⟨b,d,u,_⟩ := e
  let a := k-(3+ps.length)
  let r := p.1^(2*a)*(atPt barrier p * atPt (lines ps 1) p)
  have w : r ≠ 0 := mul_ne_zero (pow_ne_zero _ b) (mul_ne_zero d (lines_miss u))
  have f := bump_grade a ps (z/r)
  rw [show a+(3+ps.length)=k by unfold a; omega] at f
  obtain ⟨A,v⟩ := represent f
  refine ⟨A,(before_iff _ _ _).mp ?_,?_,?_,?_⟩
  · rw [← v]
    exact bump_before _ _ _ (by unfold a; omega)
  · intro x y
    rw [← v,bump,barrier_zero,zero_mul,mul_zero]
  · intro q t
    rw [← v]
    change q.1^(2*a)*(atPt barrier q * atPt (lines ps (z/r)) q) = 0
    rw [lines_hit t,mul_zero,mul_zero]
  rw [← v]
  change p.1^(2*a)*(atPt barrier p * atPt (lines ps (z/r)) p) = z
  rw [lines_scale,← mul_assoc (atPt barrier p),← mul_assoc]
  exact mul_div_cancel₀ z w

theorem interpolate {ps : List Spot} (e : Separate ps)
    (h : m+2+ps.length ≤ k) (value : Spot → ℂ) :
    ∃ A, Lower k m A ∧ (∀ x y, series k A (x+y) x y = 0) ∧
      ∀ p ∈ ps, atPt (series k A) p = value p := by
  induction ps with
  | nil => exact ⟨fun _ _ => 0,fun _ _ _ _ => rfl,fun _ _ => by simp [series],by simp⟩
  | cons p ps ih =>
    rw [List.length_cons] at h
    have eq := e
    rw [Separate] at eq
    obtain ⟨A,w,b,f⟩ := ih eq.2.2.2 (by omega)
    obtain ⟨B,l,v,s,r⟩ := change_at (k:=k) (m:=m) e (by omega) (value p-atPt (series k A) p)
    let C : Coeff := fun i j => A i j+B i j
    have t (a x y : ℂ) : series k C a x y = series k A a x y + series k B a x y := by
      simp only [series,C,mul_add,sum_add_distrib]
    refine ⟨C,fun i j u d => by simp only [C,w _ _ u d,l _ _ u d,add_zero],
      fun x y => by rw [t,b,v,add_zero],?_⟩
    intro q u
    have z : atPt (series k C) q = atPt (series k A) q + atPt (series k B) q := t _ _ _
    rw [z]
    rcases List.mem_cons.mp u with rfl|u
    · rw [r,add_sub_cancel]
    rw [s q u,f q u,add_zero]

theorem adjust {ps : List Spot} (e : Separate ps) (d : 3*m ≤ k) (h : m+2+ps.length ≤ k)
    (A : Coeff) (value : Spot → ℂ) :
    ∃ B, (∀ i j, i+j < m → i+3*j ≤ k → B i j = A i j) ∧
      (∀ x y, series k B (x+y) x y = 0) ∧ ∀ p ∈ ps, atPt (series k B) p = value p := by
  obtain ⟨C,a,b⟩ := ridge_extension d A
  obtain ⟨D,w,u,v⟩ := interpolate (m:=m) (k:=k) e h (fun p => value p - atPt (series k C) p)
  let B : Coeff := fun i j => C i j+D i j
  have t (c x y : ℂ) : series k B c x y = series k C c x y + series k D c x y := by
    simp only [series,B,mul_add,sum_add_distrib]
  refine ⟨B,fun i j l q => by simp only [B,a _ _ l q,w _ _ l q,add_zero],
    fun x y => by rw [t,b,u,add_zero],?_⟩
  intro p z
  have r : atPt (series k B) p = atPt (series k C) p + atPt (series k D) p := t _ _ _
  rw [r,v p z,add_sub_cancel]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.change_at
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.interpolate
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.Jet.adjust
end Jet
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
