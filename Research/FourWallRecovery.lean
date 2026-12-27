import FourWallCenter

/-! The even coefficients lost at a coincident pair do determine
vanishing. The two translations used in the proof have steps 2 and x. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

namespace Wall
open Drift
variable {B H M : ℝ} {m : ℕ}
variable {b c r L : ℝ}

theorem trace_line (p : Poly3 f) (d : ℂ) :
    Poly1 (fun x => trace f x d) := by
  obtain ⟨a,i⟩ := on_line p (cn1 2) var1 (cn1 d)
  obtain ⟨b,j⟩ := on_line p (cn1 2) var1 (cn1 (-d))
  exact ⟨a+b,fun u => by rw [Polynomial.eval_add,← i,← j]; rfl⟩

theorem two_reflections {F : ℂ → ℂ} (p : Poly1 F) (z0 : F 0 = 0)
    (neg : ∀ x, F (-x) = F x) (e : ∀ u, F (1+u) = F (1-u)) (x : ℂ) : F x = 0 := by
  have step (x : ℂ) : F (x+2) = F x := by
    have w := e (1+x)
    rw [show 1+(1+x) = x+2 by ring,show 1-(1+x) = -x by ring,neg] at w
    exact w
  have z (j : ℕ) : F ((j:ℂ)*2) = 0 := by
    induction j with
    | zero => simpa only [Nat.cast_zero,zero_mul] using z0
    | succ j ih => rw [Nat.cast_succ,add_mul,one_mul,step,ih]
  have inj : Function.Injective (fun j : ℕ => (j:ℂ)*2) := by
    intro i j w
    exact_mod_cast mul_right_cancel₀ (by norm_num : (2:ℂ) ≠ 0) w
  apply p.zeros (Set.infinite_range_of_injective inj) _ x
  rintro _ ⟨j,rfl⟩
  exact z j

theorem trace_zero (h : Frame f) {d : ℂ}
    (e : ∀ u, trace f (1+u) d = trace f (1-u) d) (x : ℂ) :
    trace f x d = 0 := by
  have neg (x : ℂ) : trace f (-x) d = trace f x d := by
    have q := h.flip 2 x (-d)
    rw [neg_neg] at q
    rw [trace,trace,q,h.flip,add_comm]
  apply two_reflections (trace_line h.poly d) _ neg e x
  rw [trace,h.anti 2 d 0,h.axis,h.anti 2 (-d) 0,h.axis]
  ring

theorem recover (h : Frame f) (p : Scale m f)
    (e : ∀ x d, trace f x d = 0) : f = 0 := by
  have v (x d : ℂ) : f 2 x d = 0 := by
    by_cases a : x = 0
    · rw [a,h.anti,h.axis,neg_zero]
    exact remove_average (on_line h.poly (cn1 2) (cn1 x) var1)
      (h.mirror 2 x) (h.axis 2 x) (e x) a d
  funext t x y
  change f t x y = 0
  by_cases b : t = 0
  · subst t
    have r := h.odd 0 x y
    rw [neg_zero] at r
    linear_combination r/2
  have q := p (2/t) t x y
  rw [div_mul_cancel₀ _ b,v] at q
  exact (mul_eq_zero.mp q.symm).resolve_left (pow_ne_zero _ (div_ne_zero (by norm_num) b))

theorem recover_coeff (h : Leader f) (p : Scale m f)
    (e : ∀ (d : ℂ) (i : ℕ), extract (2*i+2) (response f d) = 0) : f = 0 :=
  recover h.frame p (fun x d => trace_zero h.frame (symmetric h (e d)) x)

theorem recover_open (h : Leader f) (p : Scale m f)
    {a b c d : ℝ} (i : a < b) (j : c < d)
    (e : ∀ u ∈ Set.Ioo a b, ∀ v ∈ Set.Ioo c d, response f v u = 0) : f = 0 := by
  apply recover h.frame p
  intro x y
  apply trace_zero h.frame _ x
  intro u
  apply sub_eq_zero.mp
  have k : Set.Infinite ((fun r : ℝ => (r:ℂ)) '' Set.Ioo c d) :=
    (Set.Ioo_infinite j).image Complex.ofReal_injective.injOn
  have l : Set.Infinite ((fun r : ℝ => (r:ℂ)) '' Set.Ioo a b) :=
    (Set.Ioo_infinite i).image Complex.ofReal_injective.injOn
  have q : Poly1 (fun z => trace f (1+u) z - trace f (1-u) z) := by
    have v (r : ℂ) : Poly1 (trace f r) := by
      obtain ⟨w,rw⟩ := on_line h.poly (cn1 2) (cn1 r) var1
      refine ⟨w+w.comp (-Polynomial.X),?_⟩
      intro t
      rw [Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_neg,Polynomial.eval_X,
        ← rw,← rw]
      rfl
    obtain ⟨s,hs⟩ := v (1+u)
    obtain ⟨t,ht⟩ := v (1-u)
    exact ⟨s-t,fun z => by rw [Polynomial.eval_sub,← hs,← ht]⟩
  apply q.zeros k _ y
  rintro _ ⟨v,hv,rfl⟩
  apply (diff_poly h.poly v).zeros l _ u
  rintro _ ⟨t,ht,rfl⟩
  have z := e t ht v hv
  rw [center h] at z
  by_cases b : (t:ℂ) = 0
  · simp [b]
  exact (mul_eq_zero.mp z).resolve_left (mul_ne_zero (by norm_num) b)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.trace_zero
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.recover
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.recover_coeff
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.recover_open
end Wall
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
