import FourReflectProjective

/-! Dichotomy for the top coefficient. Either it is alternating or
the symmetric sum occupies enough degree to pay for four roots. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

variable {H S : Binary} {P : ℂ[X]}

theorem diagonal_factor (u : Axis m (normal S)) (a : ℂ)
    (e : ∀ t, S a t = P.eval t) : (Polynomial.X-C a)^m ∣ P := by
  obtain ⟨G,p,z⟩ := u
  obtain ⟨Q,w⟩ := p.line a
  change ∀ t, G t a = Q.eval t at w
  refine ⟨Q.comp (Polynomial.X-C a),?_⟩
  apply Polynomial.funext
  intro t
  have v := z (t-a) a
  rw [normal,show a+(t-a) = t by ring,e,w] at v
  rw [eval_mul,eval_pow,eval_comp,eval_sub,eval_X,eval_C]
  exact v

theorem four_lines (p : Biform S) (s : ∀ c t x, S (c*t) (c*x) = c^r * S t x)
    (y : ∀ t x, S t x = S x t) (o : ∀ t x, S (-t) x = -S t x)
    (a : Axis q S) (b : Axis m (normal S)) (nz : S ≠ 0) :
    2*q+2*m ≤ r := by
  have w : Poly3 (fun t x _ => S t x) := fun _ _ _ i h _ => p i h
  have k : Scale r (fun t x _ => S t x) := fun c t x _ => s c t x
  obtain ⟨Q,l,e⟩ := line w k Cap.id (Cap.const 1 1) (Cap.const 1 0)
  change ∀ t, S t 1 = Q.eval t at e
  have ne : Q ≠ 0 := by
    intro z
    apply nz
    funext t x
    have u : Biform (fun x t => S t x) := fun {_ _} i j => p j i
    apply cancel_off (u.line t) _ x
    intro c hc
    have i := s c (t/c) 1
    rwa [mul_div_cancel₀ _ hc,mul_one,e,z,eval_zero,mul_zero] at i
  have reci (x : ℂ) (h : x ≠ 0) : x^r * Q.eval x⁻¹ = Q.eval x := by
    have i := s x x⁻¹ 1
    rw [mul_inv_cancel₀ h,mul_one,y 1,e,e] at i
    exact i.symm
  obtain ⟨G,v,d⟩ := a
  obtain ⟨R,h⟩ := v.line 1
  change ∀ t, G t 1 = R.eval t at h
  have x0 : Polynomial.X^q ∣ Q := by
    refine ⟨R,?_⟩
    apply Polynomial.funext
    intro t
    rw [← e,d,h,eval_mul,eval_pow,eval_X]
  have x1 := diagonal_factor (P:=Q) b 1 (fun t => (y 1 t).trans (e t))
  have xm := diagonal_factor (P:=-Q) b (-1) (fun t => by rw [o,y 1,e,eval_neg])
  have i := count_three ne x0 x1 (dvd_neg.mp xm)
  have j := other_axis l ne reci x0
  omega

def MirrorBound (H : Binary) (r : ℕ) : Prop :=
  Axis 1 (paired H) ∧ Axis 4 (normal (paired H)) ∧
    ∀ q, Axis q (paired H) → Axis (q+3) (normal (paired H)) ∧
      (paired H = 0 ∨ 4*q+6 ≤ r)

theorem paired_bound (p : Biform H) (s : ∀ c t x, H (c*t) (c*x) = c^r * H t x)
    (z : ∀ t x, equation H t x = 0) (o : ∀ t x, H (-t) x = -H t x)
    (u : ∀ t x, H t (-x) = -H t x) : MirrorBound H r := by
  have b : Biform (paired H) := fun {_ _} i j => (p i j).add (p j i)
  have a (t x : ℂ) : paired H (-t) x = -paired H t x := by
    rw [paired,paired,o,u]
    ring
  have v : Axis 1 (paired H) := b.split fun x => by
    have i := a 0 x
    rw [neg_zero] at i
    linear_combination i/2
  refine ⟨v,diagonal_gain p z o v,?_⟩
  intro q h
  have k := diagonal_gain p z o h
  refine ⟨k,or_iff_not_imp_left.mpr fun ne => ?_⟩
  have e : ∀ c t x, paired H (c*t) (c*x) = c^r * paired H t x := by
    intro c t x
    simp only [paired,s,mul_add]
  have i := four_lines b e (fun t x => add_comm _ _) a h k ne
  omega

theorem mirror_top (h : Leader f) (s : Scale r f) (l : Even j) (v : Top f (j+1)) :
    MirrorBound (tip f (j+1)) (r-(j+1)) := by
  have p : Biform (tip f (j+1)) := by
    have t : tip f (j+1) = fun x y => slice f (j+1) 1 x y 0 :=
      funext fun x => funext fun y => (slice_axis f (j+1) x y).symm
    rw [t]
    exact fun {_ _} i k => slice_poly h.frame.poly _ _ _ _ _ i k (.cn 0)
  have w : j+1 ≤ r := by
    by_contra! m
    obtain ⟨t,x,u⟩ := v.1
    exact u ((line h.frame.poly s (Cap.const 1 t) (Cap.const 1 x) Cap.id).zeroAbove m)
  refine paired_bound p ?_ (leading_eq h l v) (tip_first h.frame _)
    (tip_second h.frame (l.add_odd (by decide : Odd 1)))
  intro c t x
  have a := slice_scale h.frame.poly s w 1 c t x 0
  rwa [mul_zero,slice_axis,slice_axis] at a

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.four_lines
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.paired_bound
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.mirror_top
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
