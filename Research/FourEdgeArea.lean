import FourEdgeMultiplicity

/-! # Two triangles with one vertex moving away from a common edge -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}
namespace EdgeOrder
variable {F G : Box} {f g : Tri} {i j k m : ℕ}

def parallelArea (K : ℕ → Bi) (v : Rows n) : Box :=
  fun a x y z => area K v a x y 0 x z

def thinArea (K : ℕ → Bi) (v : Rows n) : Box :=
  fun a x y z => area K v 0 a x 0 y z

theorem poly_area (v : Rows n) {a b c d e l : Four} (pa : Poly a) (pb : Poly b)
    (pc : Poly c) (pd : Poly d) (pe : Poly e) (pl : Poly l) :
    Poly (fun u => area distance v (a u) (b u) (c u) (d u) (e u) (l u)) := by
  have bt (i j : ℕ) {x y z : Four} (h : Poly x) (k : Poly y) (g : Poly z) :
      Poly (fun w => bi distance i j (x w) (y w) (z w)) :=
    (((h.sub k).pow (2*(i+1))).mul ((h.sub g).pow (2*(j+1)))).add
      (((k.sub g).pow (2*(i+1))).mul (((h.sub k).pow (2*(j+1))).sub ((h.sub g).pow (2*(j+1)))))
  have tr (i j : ℕ) {x y z : Four} (h : Poly x) (k : Poly y) (g : Poly z) :
      Poly (fun w => triangle distance i j (x w) (y w) (z w)) :=
    (bt i j h k g).sub (bt j i h k g)
  have sm {f : Quad n → Four} (p : ∀ i, Poly (f i)) (s : Finset (Quad n)) :
      Poly (fun w => ∑ i ∈ s, f i w) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty]; exact Poly.cn _
    | @insert i s hi ih => simp only [sum_insert hi]; exact (p i).add ih
  unfold area
  apply sm
  intro u
  exact (Poly.cn (v u : ℂ)).mul (((tr u.a u.b pa pb pc).mul (tr u.c u.d pd pe pl)).sub
    ((tr u.c u.d pa pb pc).mul (tr u.a u.b pd pe pl)))

theorem thin_reg (v : Rows n) : Regular (thinArea distance v) :=
  poly_area v (.cn 0) (.var 0) (.var 1) (.cn 0) (.var 2) (.var 3)

theorem flip_tri (i j : ℕ) (x y : ℂ) :
    triangle distance i j 0 (-x) (-y) = triangle distance i j 0 x y := by
  simp only [triangle,bi,distance,zero_sub,powE_neg,show -x - -y = -(x-y) by ring]

theorem parallel_laws (v : Rows n) : Correspondence (parallelArea distance v) := by
  have t (a x y z : ℂ) :
      parallelArea distance v a x y z = area distance v 0 (x-a) (y-a) 0 x z := by
    rw [parallelArea,area_translate,sub_zero,sub_zero]
  refine ⟨poly_area v (.var 0) (.var 1) (.var 2) (.cn 0) (.var 1) (.var 3),?_,?_,?_,?_⟩
  · intro a x y z
    rw [t,t,show x+a-y-a = x-a-(y-a) by ring,area,area,← sum_neg_distrib]
    apply sum_congr rfl
    intro u _
    rw [tri_reflect,tri_reflect]
    ring
  · intro a x y z
    rw [t,t,area,area,← sum_neg_distrib]
    apply sum_congr rfl
    intro u _
    rw [tri_reflect,tri_reflect]
    ring
  · intro a x y z
    rw [t,t,show -x - -a = -(x-a) by ring,show -y - -a = -(y-a) by ring]
    simp only [area,flip_tri]
  · intro a x y z
    rw [t,t,area_swap distance v,add_sub_cancel_right,add_sub_cancel_right,
      sub_neg_eq_add,sub_neg_eq_add]

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.parallel_laws
end EdgeOrder
end Graph
end
end TasakaFour.EvenRows
