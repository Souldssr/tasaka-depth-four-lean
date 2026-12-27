import FourReflectCriterion

/-! Filter the invariant expansion by i+j. The order is defined using
readings on g itself, not a chosen representation in invariant monomials. -/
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

def Before (k m : ℕ) (g : Tri) : Prop :=
  ∀ i j, i+j < m → i+3*j ≤ k → entry g i j = 0

def Span (k m : ℕ) (g : Tri) : Prop :=
  ∀ P : Tri → Prop, P 0 →
    (∀ f g, P f → P g → P (fun t x y => f t x y + g t x y)) →
    (∀ r : Mode, r.degree = k → m ≤ r.t+r.v → ∀ c : ℂ,
      P (fun t x y => wave 0 r t x y * c)) → P g

theorem lift_base (p : Grade k g) (h : HasV m g) : Span k m g := by
  intro P z add mon
  rcases p.divide (grade_delta m) (by norm_num [delta]) h with e|⟨l,r,s,e⟩
  · rwa [e]
  have a := s.generated (fun f => P (fun t x y => delta x y^(2*m)*f t x y))
  rw [show g = (fun t x y => delta x y^(2*m)*r t x y) from
    funext fun t => funext fun x => funext fun y => e t x y]
  apply a
  · simp only [Pi.zero_apply,mul_zero]
    exact z
  · intro f g u v
    simp only [mul_add]
    exact add _ _ u v
  intro d k' c
  have u := mon ⟨d.t,d.u,d.v+m⟩ (by simp only [Mode.degree] at k' ⊢; omega)
    (by dsimp; omega) c
  convert u using 1
  funext t x y
  simp only [delta,wave,pow_add,← pow_mul]
  ring

theorem filtered (p : Grade k g) (h : Before k m g) : Span k m g := by
  induction m generalizing k g with
  | zero => exact fun P z add mon => p.generated P z add (fun r d => mon r d (by omega))
  | succ m ih =>
    have v : Span k (m+1) (fun _ x y => g 0 x y) := by
      apply lift_base p.base
      apply base_V p (a:=0)
      intro i u j w d
      exact h i j (by omega) d
    intro P z add mon
    have d := p.sub p.base
    have u : P (fun t x y => g t x y - g 0 x y) := by
      rcases d.divide gradeT (by norm_num) (dropT d.toInvariant (fun _ _ => sub_self _))
        with a|⟨l,r,s,w⟩
      · rwa [a]
      have b : Before (k-1) m r := by
        intro i j a e
        have t := h (i+1) j (by omega) (by omega)
        rwa [entry,shift_row s.poly w] at t
      rw [show (fun t x y => g t x y - g 0 x y) = raised r from
        funext fun t => funext fun x => funext fun y => w t x y]
      apply ih s b (fun f => P (fun t x y => t^2 * f t x y))
      · simp only [Pi.zero_apply,mul_zero]
        exact z
      · intro f g u v
        simp only [mul_add]
        exact add _ _ u v
      intro q a b c
      have t := mon ⟨q.t+1,q.u,q.v⟩ (by simp only [Mode.degree] at a ⊢; omega)
        (by dsimp; omega) c
      convert t using 1
      funext t x y
      simp only [wave,pow_succ]
      ring
    have a := add _ _ u (v P z add mon)
    simpa only [sub_add_cancel] using a

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.lift_base
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.Layer.filtered
end Layer
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
