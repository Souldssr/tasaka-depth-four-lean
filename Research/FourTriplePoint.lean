import FourDoubleBoundary

/-! # A triple coincidence in the general primitive case -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}

theorem face_twice (sym : Symmetric K) (a b c : ℕ) (p x y : ℂ) :
    face K a b c p p x y =
      (K c p y - K c p x) * triangle K a b p x y := by
  have z (t : ℂ) : triangle K a b p p t = 0 := by
    rw [← triangle_cycle sym a b t p p,triangle_repeated sym]
  rw [face_triangle sym,sym c y p,z y,z x]
  ring

theorem nest_thrice (sym : Symmetric K) (a b c d : ℕ) (p x y : ℂ) :
    nested K a b c d p p p x y =
      (K d p y - K d p x) * (K c p y - K c p x) * triangle K a b p x y := by
  have z (t : ℂ) : triangle K a b p p t = 0 := by
    rw [← triangle_cycle sym a b t p p,triangle_repeated sym]
  simp only [perimeter sym,face_twice sym,z,sym d y p]
  ring

theorem whole_thrice (sym : Symmetric K) (h : Primitive v) (p x y : ℂ) :
    4 * whole K v p p p x y =
    ∑ u, (v u : ℂ) * ((K u.d p y - K u.d p x) *
      (K u.c p y - K u.c p x) * triangle K u.a u.b p x y) := by
  rw [fourfold K h]
  simp only [nest_thrice sym]

theorem triple_odd (h : Primitive v) (e : C₄ n v = 0) (x y : ℂ) :
    original v 0 0 x y = -original v 0 0 x (-y) := by
  have m := whole_thrice even_sym h 0 x y
  rw [(faces_iff h).mpr e _ _ _ _ _ (Or.inl rfl),mul_zero] at m
  apply eq_neg_of_add_eq_zero_left
  apply mul_left_cancel₀ (show (4:ℂ) ≠ 0 by norm_num)
  rw [mul_zero,mul_add,← whole_original,← whole_original,
    whole_thrice distance_sym h,whole_thrice distance_sym h,← sum_add_distrib]
  have k := congrArg (fun t : ℂ => 2*t) m
  rw [mul_zero,mul_sum] at k
  refine Eq.trans ?_ k.symm
  apply sum_congr rfl
  intro u _
  simp only [distance_base,even_base,powE_neg]
  linear_combination -(v u : ℂ) * (powE u.d y - powE u.d x) *
    (powE u.c y - powE u.c x) * tri_mean u.a u.b x y

#print axioms TasakaFour.EvenRows.Graph.face_twice
#print axioms TasakaFour.EvenRows.Graph.nest_thrice
#print axioms TasakaFour.EvenRows.Graph.whole_thrice
#print axioms TasakaFour.EvenRows.Graph.triple_odd
end Graph
end
end TasakaFour.EvenRows
