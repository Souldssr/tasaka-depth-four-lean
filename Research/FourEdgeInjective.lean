import FourEdgeLowest

/-! # Injective even readings with two independent reflections -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}
namespace EdgeOrder
variable {F G : Box} {f g : Tri} {i j k m : ℕ}

def panel (f : Tri) (x y z : ℂ) :=
  f x y z + f x (-y) z + f x y (-z) + f x (-y) (-z)

theorem panel_zero (p : Poly3 f) (h : Mirrors f) (v : ∀ x y z, panel f x y z = 0)
    (x y z : ℂ) : f x y z = 0 := by
  apply clear_plane p
  intro a b c ha
  have e (d : ℂ) : f a b d + f a b (-d) = 0 := by
    have q : Poly3 (fun x y z => f x y z + f x y (-z)) :=
      fun _ _ _ r s t => (p _ _ _ r s t).add (p _ _ _ r s t.neg)
    exact remove_average (on_line q (cn1 a) var1 (cn1 d))
      (fun u => by rw [h.left,h.left,neg_add])
      (by
        have i := v a 0 d
        rw [panel,neg_zero] at i
        linear_combination i / 2)
      (fun u => by unfold panel at v; linear_combination v a u d) ha b
  exact remove_average (on_line p (cn1 a) (cn1 b) var1) (h.right a b)
    (by have s := e 0; rw [neg_zero] at s; linear_combination s / 2) e ha c

theorem extract_ext {h : ℂ → ℂ} (p : Poly1 h) (v : ∀ k, extract k h = 0)
    (t : ℂ) : h t = 0 := by
  obtain ⟨q,hq⟩ := p
  have e : q = 0 := by
    ext i
    rw [Polynomial.coeff_zero,← extract_eval,← funext hq,v]
  rw [hq,e,Polynomial.eval_zero]

theorem drift_zero (p : Poly3 f) (h : Mirrors f)
    (odd : ∀ x y z, f (-x) (-y) (-z) = -f x y z)
    (v : ∀ x y z, extract 1 (drift f x y z) = 0)
    (x y z : ℂ) : f x y z = 0 := by
  have t (i : ℕ) : ∃ g : Tri, Poly3 g ∧ ∀ a b c, f a b c = a^i * g a b c := by
    induction i with
    | zero => exact ⟨f,p,fun _ _ _ => by rw [pow_zero,one_mul]⟩
    | succ i ih =>
      obtain ⟨g,q,e⟩ := ih
      obtain ⟨l,r,a⟩ := split_axis q (lowest_zero p h odd v q e)
      exact ⟨l,r,fun _ _ _ => by rw [e,a,pow_succ,mul_assoc]⟩
  apply extract_ext (on_line p var1 (cn1 y) (cn1 z)) _ x
  intro i
  obtain ⟨g,q,e⟩ := t (i+1)
  simp only [e]
  exact extract_low (on_line q var1 (cn1 y) (cn1 z)) (Nat.lt_succ_self i)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.panel_zero
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.drift_zero
end EdgeOrder
end Graph
end
end TasakaFour.EvenRows
