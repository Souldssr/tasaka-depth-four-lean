import FourEdgeSwap

/-! # The next even coefficient detects an odd leading coefficient -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}
namespace EdgeOrder
variable {F G : Box} {f g : Tri} {i j k m : ℕ}

theorem odd_slope (p : Regular G) (e : ∀ a x y z, F a x y z = a^k * G a x y z)
    (b : Odd k) (w : Order (k+2) (signed F)) (x y z : ℂ) :
    extract 1 (fun a => fourSigns G a x y z) = 0 := by
  have r : Regular (fun a x y z => fourSigns G a x y z - fourSigns G (-a) x y z) :=
    Poly.sub p.signs (p.signs.subst (Poly.var 0).neg (.var 1) (.var 2) (.var 3))
  have e₁ : (fun a => signed F a x y z) =
      (fun a => a^k * (fourSigns G a x y z - fourSigns G (-a) x y z)) := by
    funext a
    rw [signed,fourSigns_mul e,fourSigns_mul e,b.neg_pow,neg_mul,mul_sub,sub_eq_add_neg]
  have s := w (k+1) (by omega) x y z
  have t := p.signs.line var1 (cn1 x) (cn1 y) (cn1 z)
  rw [e₁,extract_shift (r.line var1 (cn1 x) (cn1 y) (cn1 z)) k 1,
    extract_sub,extract_neg t] at s
  linear_combination s / 2

theorem forward (p : Regular G) (x y z : ℂ) :
    extract 1 (fun a => G a (x+a) (y+a) (z+a)) =
    extract 1 (fun a => G 0 (x+a) (y+a) (z+a)) + extract 1 (fun a => G a x y z) := by
  have t : Regular (fun a x y z => G a x y z - G 0 x y z) :=
    Poly.sub p (p.subst (Poly.cn 0) (.var 1) (.var 2) (.var 3))
  obtain ⟨B,r,hb⟩ := t.divide (by intros; simp only [sub_self])
  have u := first_of_diff (h:=fun a => G a x y z)
    (r.line var1 (cn1 x) (cn1 y) (cn1 z)) (G 0 x y z) (fun a => hb a x y z)
  have v := first_of_diff (h:=fun a => G a (x+a) (y+a) (z+a) - G 0 (x+a) (y+a) (z+a))
    (r.line var1 (shift1 x) (shift1 y) (shift1 z)) 0
    (fun a => by rw [sub_zero]; exact hb a _ _ _)
  rw [extract_sub,add_zero,add_zero,add_zero] at v
  linear_combination v - u

theorem OddLayer.forward_zero (l : OddLayer G)
    (e : ∀ x y z, extract 1 (fun a => fourSigns G a x y z) = 0) (x y z : ℂ) :
    G 0 x y z = 0 := by
  apply drift_zero (l.reg.slice 0) l.mirror l.odd _ x y z
  intro b c d
  have r : (fun a => G a (b+a) (c+a) (d+a) + G a (b+a) (-c+a) (d+a) +
      G a (b+a) (c+a) (-d+a) + G a (b+a) (-c+a) (-d+a)) =
      fun a => fourSigns G (-a) b d c := by
    funext a
    simp only [l.swap,fourSigns,panel]
    ring
  have t : extract 1 (fun a => fourSigns G (-a) b d c) = 0 := by
    rw [extract_neg (l.reg.signs.line var1 (cn1 b) (cn1 d) (cn1 c)),e,neg_zero]
  rw [← r] at t
  have a := e b c d
  unfold fourSigns panel at a
  unfold drift
  have plus (f g : ℂ → ℂ) : extract 1 (fun a => f a + g a) = extract 1 f + extract 1 g :=
    map_add (extract 1) f g
  simp only [plus,forward l.reg] at t a ⊢
  linear_combination t - a

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.OddLayer.forward_zero
end EdgeOrder
end Graph
end
end TasakaFour.EvenRows
