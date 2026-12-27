import FourReflectPair

/-! A diagonal reflection forces the first nonzero normal coefficient
to be even. In even degree the two terms in the weighted sum reinforce. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

variable {H E L : Binary}

theorem odd_axis (p : Biform E) (z : ∀ t x, H t x = H (-t) (x+t))
    (e : ∀ t x, H t x = t^m * E t x) (l : Odd m) (x : ℂ) : E 0 x = 0 := by
  have a : Biform (fun t x => E t x + E (-t) (x+t)) :=
    fun {_ _} i j => (p i j).add (p i.neg (j.add i))
  have w : E 0 x + E (-0) (x+0) = 0 := by
    apply cancel_off (a.line x) _ 0
    intro t u
    apply mul_left_cancel₀ (pow_ne_zero m u)
    have y := z t x
    rw [e,e,l.neg_pow,neg_mul] at y
    rw [mul_add,mul_zero,y,neg_add_cancel]
  rw [neg_zero,add_zero] at w
  linear_combination w/2

theorem even_axis (p : Biform E) (w : Axis q (weighted H))
    (e : ∀ t x, H t x = t^m * E t x) (l : Even m) (v : m < q) (x : ℂ) :
    E 0 x = 0 := by
  obtain ⟨L,b,h⟩ := w
  have a : Biform (fun t x => weighted E t x - t^(q-m)*L t x) :=
    fun {_ _} i j => (j.mul (((j.add i).mul (p i.neg j)).add
      ((j.sub i).mul (p i j)))).sub ((i.pow _).mul (b i j))
  have r : Biform (fun x _ => E 0 x) := fun {_ _} i _ => p (.cn 0) i
  apply cancel_off (r.line 0) _ x
  intro u hu
  have y : weighted E 0 u - (0:ℂ)^(q-m)*L 0 u = 0 := by
    apply cancel_off (a.line u) _ 0
    intro t z
    apply mul_left_cancel₀ (pow_ne_zero m z)
    have d := h t u
    rw [weighted,e,e,l.neg_pow,show t^q = t^m*t^(q-m) by
      rw [← pow_add,Nat.add_sub_of_le v.le]] at d
    simp only [weighted]
    linear_combination d
  rw [weighted,neg_zero,add_zero,sub_zero,zero_pow (by omega),zero_mul,sub_zero] at y
  apply mul_left_cancel₀ (pow_ne_zero 2 hu)
  rw [mul_zero]
  linear_combination y/2

theorem unweight (p : Biform H) (z : ∀ t x, H t x = H (-t) (x+t))
    (w : Axis q (weighted H)) (m : ℕ) (l : m ≤ q) : Axis m H := by
  induction m with
  | zero => exact ⟨H,p,fun t x => by simp⟩
  | succ m ih =>
    obtain ⟨E,b,e⟩ := ih (by omega)
    have a : ∀ x, E 0 x = 0 := by
      rcases Nat.even_or_odd m with i|i
      · exact even_axis b w e i (by omega)
      exact odd_axis b z e i
    obtain ⟨G,k,r⟩ := b.split a
    exact ⟨G,k,fun t x => by rw [e,r,pow_one,pow_succ,mul_assoc]⟩

theorem diagonal_gain (p : Biform H) (z : ∀ b c, equation H b c = 0)
    (odd : ∀ b c, H (-b) c = -H b c) (a : Axis q (paired H)) :
    Axis (q+3) (normal (paired H)) := by
  have b : Biform (normal (paired H)) := fun {_ _} i j =>
    (p j (j.add i)).add (p (j.add i) j)
  apply unweight b _ (weighted_axis z odd a) _ le_rfl
  intro t x
  simp only [normal,paired,add_neg_cancel_right]
  rw [add_comm]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.unweight
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.diagonal_gain
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
