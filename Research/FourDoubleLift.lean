import FourTriangleProject

/-! # Removing the even average on one triangle of an alternating pair -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}

def joint (K M : ℕ → Bi) (v : Rows n) (x y s t : ℂ) :=
  ∑ u, (v u : ℂ) * (triangle K u.a u.b 0 x y * triangle M u.c u.d 0 s t -
    triangle K u.c u.d 0 x y * triangle M u.a u.b 0 s t)

theorem joint_swap (K M : ℕ → Bi) (v : Rows n) (x y s t : ℂ) :
    joint K M v x y s t = -joint M K v s t x y := by
  unfold joint
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro u _
  ring

open Polynomial in
theorem joint_poly (M : ℕ → Bi) (v : Rows n) (x s t : ℂ) :
    Poly1 (fun y => joint distance M v x y s t) := by
  choose f hf using (fun i j => tri_polynomial i j x)
  refine ⟨∑ u, Polynomial.C (v u : ℂ) *
    (f u.a u.b * Polynomial.C (triangle M u.c u.d 0 s t) -
     f u.c u.d * Polynomial.C (triangle M u.a u.b 0 s t)),fun y => ?_⟩
  simp only [joint,eval_finsetSum,eval_mul,eval_sub,eval_C]
  apply sum_congr rfl
  intro u _
  rw [← hf u.a u.b y,← hf u.c u.d y]

theorem joint_restore {M : ℕ → Bi} {x s t : ℂ}
    (h : ∀ y, joint evenShift M v x y s t = 0) (y : ℂ) :
    joint distance M v x y s t = 0 := by
  by_cases hx : x=0
  · simp [joint,hx,tri_edge_zero]
  apply remove_average (joint_poly M v x s t) _ _ _ hx y
  · intro a
    unfold joint
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro u _
    rw [tri_reflect,tri_reflect]
    ring
  · simp only [joint,tri_at_zero,zero_mul,sub_zero,mul_zero,sum_const_zero]
  intro a
  rw [← mul_zero (2:ℂ),← h a]
  unfold joint
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro u _
  linear_combination -(v u : ℂ) * triangle M u.c u.d 0 s t * tri_mean u.a u.b x a +
    (v u : ℂ) * triangle M u.a u.b 0 s t * tri_mean u.c u.d x a

#print axioms TasakaFour.EvenRows.Graph.joint_poly
#print axioms TasakaFour.EvenRows.Graph.joint_restore
end Graph
end
end TasakaFour.EvenRows
