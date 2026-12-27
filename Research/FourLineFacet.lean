import FourLineTaylor

/-! # An alternating triangle has odd top degree and a forced next coefficient -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}
namespace EdgeOrder
variable {F G : Box} {f g : Tri} {i j k m : ℕ}

def facet (F : Box) (k : ℕ) : Tri :=
  fun x y z => extract k (fun a => F a x y z)

theorem TopAt.odd (p : Regular F) (e : TopAt F m)
    (s : ∀ a x y z, F (x-a) x y z = -F a x y z) : Odd m := by
  obtain ⟨x,y,z,h⟩ := e.1
  rcases Nat.even_or_odd m with u|u
  · exfalso
    have a := reflected_read (m:=m) (p.line var1 (cn1 x) (cn1 y) (cn1 z))
      (fun i hi => e.2 i (by omega) x y z) x
    have b : (fun t => F (x-t) x y z) = -(fun t => F t x y z) :=
      funext (fun t => s t x y z)
    rw [b,map_neg,e.2 (m+1) (by omega) x y z,mul_zero,zero_mul,add_zero,
      u.neg_one_pow,mul_one] at a
    exact h (by linear_combination -a/2)
  exact u

theorem TopAt.next (p : Regular F) (e : TopAt F (m+1))
    (s : ∀ a x y z, F (x-a) x y z = -F a x y z) (x y z : ℂ) :
    facet F m x y z = -(((m:ℂ)+1)/2) * x * facet F (m+1) x y z := by
  have a := reflected_read (m:=m) (p.line var1 (cn1 x) (cn1 y) (cn1 z))
    (fun i hi => e.2 i hi x y z) x
  have u : Even m := by
    have h := e.odd p s
    rw [Nat.even_iff]
    rw [Nat.odd_iff] at h
    omega
  have b : (fun t => F (x-t) x y z) = -(fun t => F t x y z) :=
    funext (fun t => s t x y z)
  rw [b,map_neg,u.neg_one_pow,mul_one] at a
  unfold facet
  linear_combination -a/2

theorem thin_mirror (v : Rows n) (a x y z : ℂ) :
    thinArea distance v (x-a) x y z = -thinArea distance v a x y z := by
  unfold thinArea
  rw [area_rev distance_sym,area_rev distance_sym v 0 a x,
    neg_neg,neg_eq_iff_eq_neg,area,area,← sum_neg_distrib]
  apply sum_congr rfl
  intro u _
  rw [tri_reflect,tri_reflect]
  ring

theorem thin_flip (v : Rows n) (a x y z : ℂ) :
    thinArea distance v (-a) (-x) y z = thinArea distance v a x y z := by
  simp only [thinArea,area,flip_tri]

theorem thin_top_flip (v : Rows n) (e : TopAt (thinArea distance v) m) (x y z : ℂ) :
    facet (thinArea distance v) m (-x) y z = -facet (thinArea distance v) m x y z := by
  have h := opposite_read ((thin_reg v).line var1 (cn1 (-x)) (cn1 y) (cn1 z)) m
  simp only [thin_flip,(e.odd (thin_reg v) (thin_mirror v)).neg_one_pow,mul_neg_one] at h
  exact (neg_eq_iff_eq_neg.mp h.symm)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.TopAt.odd
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.TopAt.next
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.thin_top_flip
end EdgeOrder
end Graph
end
end TasakaFour.EvenRows
