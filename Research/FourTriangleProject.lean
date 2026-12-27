import FourDoubleReading

/-! # Removing the even average of a triangle on a fixed edge -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}

theorem tri_mean (i j : ℕ) (x y : ℂ) :
    2 * triangle evenShift i j 0 x y =
    triangle distance i j 0 x y + triangle distance i j 0 x (-y) := by
  simp only [triangle,bi,even_base,distance_base]
  simp only [distance,evenShift,powE_neg,sub_neg_eq_add]
  ring

theorem tri_reflect (i j : ℕ) (x y : ℂ) :
    triangle distance i j 0 x (x-y) = -triangle distance i j 0 x y := by
  simp only [triangle,bi,distance_base]
  simp only [distance,sub_sub_cancel]
  ring

theorem tri_at_zero (i j : ℕ) (x : ℂ) :
    triangle distance i j 0 x 0 = 0 := by
  rw [triangle_cycle distance_sym,triangle_repeated distance_sym]

theorem tri_edge_zero (i j : ℕ) (x : ℂ) :
    triangle distance i j 0 0 x = 0 := by
  rw [← triangle_cycle distance_sym i j x 0 0,triangle_repeated distance_sym]

theorem remove_average {f : ℂ → ℂ} {x : ℂ} (hf : Poly1 f)
    (hr : ∀ y, f (x-y) = -f y) (hz : f 0 = 0)
    (he : ∀ y, f y + f (-y) = 0) (hx : x ≠ 0) (y : ℂ) : f y = 0 := by
  have e (t : ℂ) : f (x+t) = f t := by
    rw [← sub_neg_eq_add,hr]
    linear_combination -he t
  have g (m : ℕ) : f (m*x) = 0 := by
    induction m with
    | zero => simpa only [Nat.cast_zero,zero_mul] using hz
    | succ m ih => rw [Nat.cast_succ,add_mul,one_mul,add_comm _ x,e,ih]
  have h : Function.Injective (fun i : ℕ => (i:ℂ)*x) := by
    intro i j eq
    exact_mod_cast mul_right_cancel₀ hx eq
  apply hf.zeros (Set.infinite_range_of_injective h) _ y
  rintro _ ⟨m,rfl⟩
  exact g m

open Polynomial in
theorem tri_polynomial (i j : ℕ) (x : ℂ) :
    Poly1 (fun y => triangle distance i j 0 x y) := by
  let v (k : ℕ) (p : ℂ[X]) := p^(2*(k+1))
  let b (a b : ℕ) : ℂ[X] :=
    v a (Polynomial.C x) * v b Polynomial.X + v a (Polynomial.C x - Polynomial.X) *
      (v b (Polynomial.C x) - v b Polynomial.X)
  refine ⟨b i j - b j i,fun y => ?_⟩
  simp only [triangle,bi,distance_base]
  simp only [b,v,distance,powE,eval_sub,eval_add,eval_mul,
    eval_pow,eval_C,eval_X]

#print axioms TasakaFour.EvenRows.Graph.tri_mean
#print axioms TasakaFour.EvenRows.Graph.tri_reflect
#print axioms TasakaFour.EvenRows.Graph.remove_average
#print axioms TasakaFour.EvenRows.Graph.tri_polynomial
end Graph
end
end TasakaFour.EvenRows
