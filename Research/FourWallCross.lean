import FourWallWindow

/-! Apply the second reflection in the free variable. This gives a
skew relation among the lower evaluations alone, and retains enough
information on one arbitrarily small triangle to detect vanishing. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

namespace Probe

namespace Wall
open Drift
variable {B H M : ℝ} {m : ℕ}
variable {b c r L : ℝ}

def cross (f : Tri) (u v : ℂ) :=
  v * (response f (1+v) u - response f (1-v) u)

theorem trace_anti (h : Frame f) (x y : ℂ) : trace f x y = -trace f y x := by
  have v := h.flip 2 y (-x)
  rw [neg_neg] at v
  rw [trace,trace,h.anti 2 y x,h.anti 2 (-y) x,v]
  ring

theorem cross_eq (h : Leader f) (u v : ℂ) :
    cross f u v = 4*u*v*(trace f (1+u) (1+v) - trace f (1-u) (1+v) -
      trace f (1+u) (1-v) + trace f (1-u) (1-v)) := by
  rw [cross,center h,center h]
  ring

theorem cross_skew (h : Leader f) (u v : ℂ) : cross f u v = -cross f v u := by
  rw [cross_eq h,cross_eq h,trace_anti h.frame (1+u) (1+v),
    trace_anti h.frame (1-u) (1+v),trace_anti h.frame (1+u) (1-v),
    trace_anti h.frame (1-u) (1-v)]
  ring

theorem response_poly (h : Leader f) (u : ℂ) : Poly1 (fun d => response f d u) := by
  obtain ⟨p,a⟩ := trace_line h.poly (1+u)
  obtain ⟨q,b⟩ := trace_line h.poly (1-u)
  refine ⟨Polynomial.C (4*u) * (q-p),?_⟩
  intro d
  rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub,← a,← b]
  change response f d u = 4*u*(trace f d (1-u)-trace f d (1+u))
  rw [center h,trace_anti h.frame (1+u) d,trace_anti h.frame (1-u) d]
  ring

theorem response_zero (h : Leader f) {u : ℂ} {a b : ℝ} (i : 0 ≤ a) (j : a < b)
    (e : ∀ v ∈ Set.Ioo a b, cross f u v = 0) (d : ℂ) : response f d u = 0 := by
  have p := response_poly h u
  apply two_reflections p _ _ _ d
  · simp only [center h,trace,neg_zero,h.frame.axis,add_zero,sub_zero,mul_zero]
  · intro x
    simp only [center h,trace,neg_neg]
    ring
  intro x
  apply sub_eq_zero.mp
  have t : Poly1 (fun y : ℂ => response f (1+y) u - response f (1-y) u) := by
    obtain ⟨q,w⟩ := p
    refine ⟨q.comp (1+Polynomial.X) - q.comp (1-Polynomial.X),?_⟩
    intro y
    rw [Polynomial.eval_sub,Polynomial.eval_comp,Polynomial.eval_comp,Polynomial.eval_add,
      Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X,← w,← w]
  have l : Set.Infinite ((fun r : ℝ => (r:ℂ)) '' Set.Ioo a b) :=
    (Set.Ioo_infinite j).image Complex.ofReal_injective.injOn
  apply t.zeros l _ x
  rintro _ ⟨v,hv,rfl⟩
  exact (mul_eq_zero.mp (show (v:ℂ) * _ = 0 from e v hv)).resolve_left
    (Complex.ofReal_ne_zero.mpr (i.trans_lt hv.1).ne')

theorem recover_cross (h : Leader f) (p : Scale m f) {ε : ℝ} (a : 0 < ε)
    (e : ∀ u v : ℝ, 0 < u → u < v → v < ε → cross f u v = 0) : f = 0 := by
  apply recover_open h p (show (0:ℝ) < ε/2 by linarith) (show (0:ℝ) < 1 by norm_num)
  intro u hu d _
  apply response_zero h (show 0 ≤ ε/2 by linarith) (show ε/2 < ε by linarith)
  exact fun v hv => e u v hu.1 (hu.2.trans hv.1) hv.2

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.cross_eq
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.cross_skew
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.response_zero
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Wall.recover_cross
end Wall
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
