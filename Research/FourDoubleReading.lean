import FourDoubleArea

/-! # A three-variable identity for each linear reading of the first variable -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}

def reading (K : ℕ → Bi) (v : Rows n) (L : (ℂ → ℂ) →ₗ[ℂ] ℂ) : Edges :=
  fun b c p x y => L (fun a => area K v a b c p x y)

def balance (f : Edges) (b c d : ℂ) : ℂ :=
  f b 0 0 c d + f c 0 0 b d - f b 0 b c d + f c 0 b c d +
  f b c 0 b d - f b c 0 c d

theorem read_zero (h : C₄ n (doubleRow v) = 0)
    (L : (ℂ → ℂ) →ₗ[ℂ] ℂ) (b c d : ℂ) :
    balance (reading evenShift v L) b c d = 0 := by
  have e (a : ℂ) := eliminate even_sym v 0 a b c d
  simp only [(double_iff v).mp h,zero_add,area_cycle even_sym v 0] at e
  let f := fun x y z t u a => area evenShift v a x y z t u
  have z : f b 0 0 c d + f c 0 0 b d - f b 0 b c d + f c 0 b c d +
      f b c 0 b d - f b c 0 c d = 0 := by
    funext a
    exact (e a).symm
  have m := congrArg L z
  simp only [map_add,map_sub,map_zero] at m
  exact m

theorem read_repeated (h : C₄ n (doubleRow v) = 0)
    (L : (ℂ → ℂ) →ₗ[ℂ] ℂ) (b c d : ℂ) :
    reading evenShift v L b 0 0 b d = 0 ∧
    reading evenShift v L b c 0 b c = 0 := by
  constructor
  · have z : (fun a => area evenShift v a b 0 0 b d) = 0 := by
      funext a
      rw [← area_cycle even_sym v 0 a b]
      exact double_repeat h _ _ _ _ (by simp)
    rw [reading,z,map_zero]
  have z : (fun a => area evenShift v a b c 0 b c) = 0 := by
    funext a
    rw [area_cycle even_sym v a b c,area_rev even_sym v b c a,
      area_swap evenShift v b a c,← area_cycle even_sym v c 0 b,
      area_swap evenShift v c 0 b,← area_cycle even_sym v c b a,
      area_swap evenShift v c b a]
    change - - - - sectionValue evenShift v c 0 b b a = 0
    rw [double_repeat h c 0 b a (by simp)]
    simp
  rw [reading,z,map_zero]

#print axioms TasakaFour.EvenRows.Graph.read_zero
#print axioms TasakaFour.EvenRows.Graph.read_repeated
end Graph
end
end TasakaFour.EvenRows
