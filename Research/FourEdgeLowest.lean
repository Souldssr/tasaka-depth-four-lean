import FourEdgeDrift

/-! # Recovering an odd polynomial from the even part of a directional derivative -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}
namespace EdgeOrder
variable {F G : Box} {f g : Tri} {i j k m : ℕ}

theorem split_axis (p : Poly3 f) (e : ∀ y z, f 0 y z = 0) :
    ∃ g : Tri, Poly3 g ∧ ∀ x y z, f x y z = x*g x y z := by
  have t : Regular (fun a y z _ => f a y z) := p _ _ _ (.var 0) (.var 1) (.var 2)
  obtain ⟨G,b,h⟩ := t.divide (fun y z _ => e y z)
  exact ⟨fun a y z => G a y z 0,fun _ _ _ hx hy hz =>
    b.subst hx hy hz (Poly.cn 0),fun x y z => h x y z 0⟩

theorem clear_plane (p : Poly3 g) (e : ∀ x y z, x ≠ 0 → g x y z = 0) (x y z : ℂ) :
    g x y z = 0 :=
  cancel_off (on_line p var1 (cn1 y) (cn1 z)) (fun t => e t y z) x

theorem Mirrors.strip (h : Mirrors f) (p : Poly3 g)
    (e : ∀ x y z, f x y z = x^m*g x y z) : Mirrors g := by
  constructor
  · have t : Poly3 (fun x y z => g x (x-y) z + g x y z) :=
      fun _ _ _ a b c => (p _ _ _ a (a.sub b) c).add (p _ _ _ a b c)
    intro x y z
    apply eq_neg_of_add_eq_zero_left
    apply clear_plane t
    intro a b c ha
    apply mul_left_cancel₀ (pow_ne_zero m ha)
    rw [mul_add,← e,← e,h.left,neg_add_cancel,mul_zero]
  · have t : Poly3 (fun x y z => g x y (x-z) + g x y z) :=
      fun _ _ _ a b c => (p _ _ _ a b (a.sub c)).add (p _ _ _ a b c)
    intro x y z
    apply eq_neg_of_add_eq_zero_left
    apply clear_plane t
    intro a b c ha
    apply mul_left_cancel₀ (pow_ne_zero m ha)
    rw [mul_add,← e,← e,h.right,neg_add_cancel,mul_zero]

theorem lowest_zero (p : Poly3 f) (h : Mirrors f)
    (odd : ∀ x y z, f (-x) (-y) (-z) = -f x y z)
    (v : ∀ x y z, extract 1 (drift f x y z) = 0)
    (q : Poly3 g) (e : ∀ x y z, f x y z = x^m*g x y z) (y z : ℂ) :
    g 0 y z = 0 := by
  have b := h.strip q e
  by_cases b₂ : m = 2
  · subst m
    have t : Poly3 (fun x y z => g (-x) (-y) (-z) + g x y z) :=
      fun _ _ _ a b c => (q _ _ _ a.neg b.neg c.neg).add (q _ _ _ a b c)
    have i := clear_plane t (fun x y z hx => by
      apply mul_left_cancel₀ (pow_ne_zero 2 hx)
      have k := odd x y z
      rw [e,e,neg_sq] at k
      rw [mul_add,k,neg_add_cancel,mul_zero]) 0 y z
    rw [neg_zero,← zero_sub y,← zero_sub z,b.left,b.right] at i
    linear_combination i / 2
  obtain ⟨R,hr,rr,detect⟩ := rectangle q
  apply detect _ _ _ y z
  · intro a c
    exact (mul_eq_zero.mp (scale_test p h e hr rr v a c)).resolve_left
      (sub_ne_zero.mpr (by exact_mod_cast b₂))
  · intro a
    have t := b.right 0 a 0
    rw [sub_zero] at t
    linear_combination t / 2
  · intro a
    have t := b.left 0 0 a
    rw [sub_zero] at t
    linear_combination t / 2

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.lowest_zero
end EdgeOrder
end Graph
end
end TasakaFour.EvenRows
