import FourReflectLeading

/-! The same interpolation now acts in the transposed direction.
The assertions concern an arbitrary homogeneous leading form. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree Polynomial
variable {f g : Tri}

namespace Probe
namespace Elimination
open Drift
variable {q r m j : ℕ}

variable {H E : Binary}

def Lines (r : ℕ) (E : Binary) : Prop :=
  ∀ {t x : ℂ → ℂ}, Cap 1 t → Cap 1 x → Cap r (fun u => E (t u) (x u))

def edgeValue (H : Binary) (x : ℂ) := x*H 2 x

def east (E : Binary) (u : ℂ) :=
  2*((1-u)*E (1+u) (1-u)) + mix E (1+u) (1-u) (1+u)
def west (E : Binary) (u : ℂ) :=
  2*((1+u)*E (1-u) (1+u)) - mix E (1-u) (1-u) (1+u)
def far (E : Binary) (q : ℕ) (u : ℂ) :=
  (2*(-2)^q)*((1-u)*E (-2*u) (1-u) - (1+u)*E (-2*u) (1+u))

theorem split_eq (z : ∀ b c, equation H b c = 0) (w : ∀ t x, H t x = t^q * E t x)
    (u : ℂ) : 2*u*(edgeValue H (1-u)-edgeValue H (1+u)) =
      ((1+u)^(q+1)*east E u + (1-u)^(q+1)*west E u) + u^q*far E q u := by
  have a := z (1-u) (1+u)
  unfold equation at a
  rw [show 1-u+(1+u) = 2 by ring,show 1-u-(1+u) = -2*u by ring] at a
  simp only [east,west,far,edgeValue,mix,w,pow_succ,mul_pow] at a ⊢
  linear_combination -a

theorem prod_cap (v : Lines r E) {x t : ℂ → ℂ} (a : Cap 1 x) (b : Cap 1 t) :
    Cap (r+1) (fun u => x u * E (t u) (x u)) := by
  simpa only [Nat.one_add] using a.mul (v b a)

theorem mix_cap (v : Lines r E) {b c t : ℂ → ℂ}
    (a : Cap 1 b) (d : Cap 1 c) (l : Cap 1 t) :
    Cap (r+1) (fun u => mix E (t u) (b u) (c u)) := by
  simpa only [Nat.one_add,mix] using
    ((d.add a).mul (v l (d.sub a))).add ((d.sub a).mul (v l (d.add a)))

theorem side_caps (p : Lines r E) (q : ℕ) :
    Cap (r+1) (east E) ∧ Cap (r+1) (west E) ∧ Cap (r+1) (far E q) := by
  have a := (Cap.const 1 1).add Cap.id
  have b := (Cap.const 1 1).sub Cap.id
  have n := Cap.id.times (-2)
  unfold east west far
  exact ⟨((prod_cap p b a).times 2).add (mix_cap p b a a),
    ((prod_cap p a b).times 2).sub (mix_cap p b a b),
    ((prod_cap p b n).sub (prod_cap p a n)).times _⟩

theorem edge_cap (p : Lines r E) (w : ∀ t x, H t x = t^q * E t x)
    {x : ℂ → ℂ} (a : Cap 1 x) : Cap (r+1) (fun u => edgeValue H (x u)) := by
  simpa only [Nat.one_add,edgeValue,w] using a.mul ((p (Cap.const 1 2) a).times (2^q))

theorem binary_gap (p : Lines r E) (w : ∀ t x, H t x = t^q * E t x)
    (z : ∀ b c, equation H b c = 0) (odd : ∀ t x, H t (-x) = -H t x)
    (g : 3*(r+1)+3 < q) (x : ℂ) : edgeValue H x = 0 := by
  have a := edge_cap p w ((Cap.const 1 1).add Cap.id)
  have b := edge_cap p w ((Cap.const 1 1).sub Cap.id)
  have s : Cap (r+1+1) (fun u => 2*u*(edgeValue H (1-u)-edgeValue H (1+u))) := by
    simpa only [Nat.one_add] using (Cap.id.times 2).mul (b.sub a)
  obtain ⟨e,d,f⟩ := side_caps p q
  have t := gap s e d f.poly (by
    intro u
    rw [sub_neg_eq_add,← sub_eq_add_neg]
    ring) g (split_eq z w)
  apply Wall.two_reflections (F:=edgeValue H) (edge_cap p w Cap.id).poly _ _ _ x
  · simp [edgeValue]
  · intro u
    simp only [edgeValue,odd,neg_mul_neg]
  · intro u
    by_cases v : u = 0
    · simp [v]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp (t u)).resolve_left
      (mul_ne_zero (by norm_num) v))).symm

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.Probe.Elimination.binary_gap
end Elimination
end Probe

end
end TasakaFour.EvenRows.Graph.EdgeOrder
