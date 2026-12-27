import FourGraphCriterion

/-! # Alternating the marked edge in the five-point formula -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}

abbrev Edges := ℂ → ℂ → ℂ → ℂ → ℂ → ℂ

structure Laws (g : Edges) : Prop where
  flip : ∀ x y t r s, g x y t r s = -g y x t r s
  last : ∀ x y t r s, g x y t r s = g x y t s r
  cyc : ∀ x y t r s, g x y t r s + g x y r s t + g x y s t r = 0

def edge (K : ℕ → Bi) (v : Rows n) : Edges := fun x y t r s =>
  side K v x y x r t s - side K v x y y r t s

theorem side_flip (sym : Symmetric K) (v : Rows n) (a b p x y z : ℂ) :
    side K v a b p x y z = side K v b a p x y z := by
  apply sum_congr rfl
  intro u _
  rw [sym _ a b]

theorem side_rev (sym : Symmetric K) (v : Rows n) (a b p x y z : ℂ) :
    side K v a b p x y z = side K v a b p z y x := by
  apply sum_congr rfl
  intro u _
  rw [face_rev sym _ _ _ p x y z]

theorem side_cycle (sym : Symmetric K) (v : Rows n) (a b p x y z : ℂ) :
    side K v a b p x y z = side K v a b x y z p := by
  apply sum_congr rfl
  intro u _
  rw [face_cycle sym _ _ _ p x y z]

theorem side_sum (sym : Symmetric K) (v : Rows n) (a b p x y z : ℂ) :
    side K v a b p x y z + side K v a b p y z x + side K v a b p z x y = 0 := by
  simp only [side,← sum_add_distrib]
  apply sum_eq_zero
  intro u _
  rw [← mul_add,← mul_add,← mul_add,← mul_add,face_sum sym,mul_zero,mul_zero]

theorem edge_laws (sym : Symmetric K) (v : Rows n) : Laws (edge K v) := by
  constructor
  · intro x y t r s
    rw [edge,edge,side_flip sym v y x,side_flip sym v y x,neg_sub]
  · intro x y t r s
    rw [edge,edge,side_rev sym v x y x,side_rev sym v x y y]
  intro x y t r s
  unfold edge
  linear_combination side_sum sym v x y x r t s - side_sum sym v x y y r t s

def walk (g : Edges) : Edges := fun p x y z w =>
  g p x z y w + g x y w z p + g y z p w x + g z w x p y + g w p y x z

theorem walk_edge (sym : Symmetric K) (v : Rows n) (p x y z w : ℂ) :
    walk (edge K v) p x y z w = pentagon K v p x y z w := by
  unfold walk edge pentagon
  rw [← side_cycle sym v x y p x z w,← side_cycle sym v x y p y z w,
    ← side_cycle sym v y z x y w p,← side_cycle sym v y z p x y w,
    ← side_cycle sym v y z x z w p,← side_cycle sym v y z p x z w,
    side_cycle sym v z w z p x y,side_cycle sym v z w w p x y,
    side_cycle sym v w p w x y z]
  ring

#print axioms TasakaFour.EvenRows.Graph.edge_laws
#print axioms TasakaFour.EvenRows.Graph.walk_edge
end Graph
end
end TasakaFour.EvenRows
