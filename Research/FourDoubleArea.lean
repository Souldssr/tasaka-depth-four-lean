import FourDoubleRepeat

/-! # Eliminating the product at the shared vertex before taking a coefficient -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}

abbrev Six := ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ

def area (K : ℕ → Bi) (v : Rows n) : Six := fun p x y q z w =>
  ∑ u, (v u : ℂ) * (triangle K u.a u.b p x y * triangle K u.c u.d q z w -
                     triangle K u.c u.d p x y * triangle K u.a u.b q z w)

theorem area_swap (K : ℕ → Bi) (v : Rows n) (p x y q z w : ℂ) :
    area K v p x y q z w = -area K v q z w p x y := by
  unfold area
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro u _
  ring

theorem area_cycle (sym : Symmetric K) (v : Rows n) (p x y q z w : ℂ) :
    area K v p x y q z w = area K v x y p q z w := by
  apply sum_congr rfl
  intro u _
  rw [triangle_cycle sym _ _ p x y,triangle_cycle sym _ _ p x y]

theorem area_rev (sym : Symmetric K) (v : Rows n) (p x y q z w : ℂ) :
    area K v p x y q z w = -area K v p y x q z w := by
  unfold area
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro u _
  rw [triangle_rev sym _ _ p x y,triangle_rev sym _ _ p x y]
  ring

theorem loop_area (sym : Symmetric K) (v : Rows n) (p a b c d : ℂ) :
    loopSum (sectionValue K v) p a b c d =
      area K v p a b p c d + area K v a b c p a d - area K v p a b b c d -
      area K v a b c p c d + area K v p a d b c d := by
  change area K v p a b p c d + area K v a b c a d p + area K v b c d b p a +
    area K v c d p c a b + area K v d p a d b c = _
  rw [area_swap K v a b c a d p,← area_cycle sym v p a d,
    area_swap K v p a d a b c,area_swap K v b c d b p a,
    area_cycle sym v b p a,area_cycle sym v c d p,area_cycle sym v d p c,
    area_swap K v p c d c a b,area_cycle sym v c a b p c d,
    area_cycle sym v d p a,area_swap K v p a d d b c,area_cycle sym v d b c,
    area_swap K v b c d p a d]
  ring

theorem eliminate (sym : Symmetric K) (v : Rows n) (p a b c d : ℂ) :
    loopSum (sectionValue K v) p a b c d + loopSum (sectionValue K v) p a c b d =
    area K v p a b p c d + area K v p a c p b d -
    area K v p a b b c d + area K v p a c b c d +
    area K v a b c p b d - area K v a b c p c d := by
  have f (x y z : ℂ) : area K v x y z c b d = -area K v x y z b c d := by
    rw [area_swap K v x y z c b d,← area_cycle sym v d c b,
      area_rev sym v d c b,area_cycle sym v d b c,area_swap K v b c d]
    ring
  rw [loop_area sym,loop_area sym,area_rev sym v a c b p a d,
    area_rev sym v a c b p b d,f,f]
  ring

#print axioms TasakaFour.EvenRows.Graph.loop_area
#print axioms TasakaFour.EvenRows.Graph.eliminate
end Graph
end
end TasakaFour.EvenRows
