import FourLayerSwap

/-! A homogeneous odd form with order at least q at the first axis
gains two more orders when its q-th coefficient is zero. -/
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

variable {S G : Binary}

theorem axis_step (p : Biform G) (u : ∀ t x, S t x = t^q*G t x)
    (l : q ≤ r) (s : ∀ c t x, S (c*t) (c*x) = c^r*S t x)
    (c t x : ℂ) (ne : c ≠ 0) : G (c*t) (c*x) = c^(r-q) * G t x := by
  have a : Biform (fun t x => G (c*t) (c*x) - c^(r-q)*G t x) :=
    fun {_ _} i j => (p ((Poly.cn c).mul i) ((Poly.cn c).mul j)).sub
      ((Poly.cn _).mul (p i j))
  apply sub_eq_zero.mp
  apply cancel_off (a.line x) _ t
  intro t h
  apply sub_eq_zero.mpr
  apply mul_left_cancel₀ (pow_ne_zero q (mul_ne_zero ne h))
  rw [← u,s,u t x,mul_pow,mul_assoc (c^q),mul_left_comm (t^q),← mul_assoc (c^q),
    ← pow_add,Nat.add_sub_of_le l]

theorem gain_two (p : Biform G) (u : ∀ t x, S t x = t^q*G t x)
    (l : q ≤ r) (s : ∀ c t x, S (c*t) (c*x) = c^r*S t x)
    (o : ∀ t x, S (-t) x = -S t x) (h : Odd q) (v : G 0 1 = 0) :
    Axis (q+2) S := by
  have z (x : ℂ) : G 0 x = 0 := by
    have w : Biform (fun t x => G x t) := fun {_ _} i j => p j i
    apply cancel_off (w.line 0) _ x
    intro c ne
    have e := axis_step p u l s c 0 1 ne
    rwa [mul_zero,mul_one,v,mul_zero] at e
  obtain ⟨H,b,e⟩ := p.split z
  have a (t x : ℂ) : S t x = t^(q+1)*H t x := by rw [u,e,pow_one,pow_succ t q,mul_assoc]
  have f (x : ℂ) : H 0 x = 0 := by
    have w : Biform (fun t x => H (-t) x + H t x) :=
      fun {_ _} i j => (b i.neg j).add (b i j)
    have k : H (-0) x + H 0 x = 0 := by
      apply cancel_off (w.line x) _ 0
      intro t n
      have d := o t x
      rw [a,a,pow_succ,h.neg_pow,neg_mul_neg,← pow_succ] at d
      apply mul_left_cancel₀ (pow_ne_zero (q+1) n)
      rw [mul_add,d,neg_add_cancel,mul_zero]
    rw [neg_zero] at k
    linear_combination k/2
  obtain ⟨K,w,d⟩ := b.split f
  refine ⟨K,w,fun t x => ?_⟩
  rw [a,d,pow_one,← mul_assoc,← pow_succ]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.axis_step
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.gain_two
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
