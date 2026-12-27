import FourCrownLead

/-! # A three-variable obstruction from a nonzero pair of triangles -/
namespace TasakaFour.EvenRows
noncomputable section
open Finset BrownThree
namespace Graph
variable {n : ℕ} {u : Quad n} {v : Rows n}
variable {K : ℕ → Bi}
namespace EdgeOrder
variable {F G : Box} {f g : Tri} {i j k m : ℕ}

structure Leader (f : Tri) : Prop where
  poly : Poly3 f
  odd : ∀ t x y, f (-t) x y = -f t x y
  flip : ∀ t x y, f t (-x) (-y) = f t x y
  anti : ∀ t x y, f t y x = -f t x y
  mirror : ∀ t x y, f t x (x-y) = -f t x y
  edge : ∀ x y, f x x y = 0
  sum : ∀ b c d, balance (lead f) b c d = 0
  paired : ∀ b c, lead f b c 0 b c = 0

theorem crown_leader (h : C₄ n (doubleRow v) = 0)
    (e : TopAt (thinArea distance v) (m+1)) : Leader (crown v m) := by
  refine ⟨crown_poly v m,crown_odd e,?_,?_,?_,crown_equal h m,?_,?_⟩
  · intro t x y
    simp only [crown,facet,thinArea,area,flip_tri]
  · intro t x y
    have r : (fun a => thinArea distance v a t y x) =
        -(fun a => thinArea distance v a t x y) := by
      funext a
      simp only [thinArea,Pi.neg_apply]
      rw [area_swap distance v,area_rev distance_sym,area_swap distance v 0 x y,neg_neg]
    rw [crown,facet,r,map_neg,mul_neg]
    rfl
  · intro t x y
    have r : (fun a => thinArea distance v a t x (x-y)) =
        -(fun a => thinArea distance v a t x y) := by
      funext a
      simp only [thinArea,area,Pi.neg_apply,← sum_neg_distrib]
      apply sum_congr rfl
      intro u _
      rw [tri_reflect,tri_reflect]
      ring
    rw [crown,facet,r,map_neg,mul_neg]
    rfl
  · rw [← lead_read e]
    exact read_zero h _
  rw [← lead_read e]
  exact fun b c => (read_repeated h _ b c 0).2

theorem leader_failure (h : C₄ n (doubleRow v) = 0)
    (a b x y : ℂ) (ne : area distance v 0 a b 0 x y ≠ 0) :
    ∃ f, Leader f ∧ ∃ t r s, f t r s ≠ 0 := by
  obtain ⟨m,e⟩ := (thin_reg v).choose_top a b x y ne
  cases m with
  | zero => exact False.elim (by have := e.odd (thin_reg v) (thin_mirror v); simp at this)
  | succ m => exact ⟨crown v m,crown_leader h e,crown_nonzero e⟩

theorem double_of_leader
    (kill : ∀ f, Leader f → ∀ t r s, f t r s = 0)
    (h : C₄ n (doubleRow v) = 0) (a b c d x y : ℂ) :
    area distance v a b c d x y = 0 := by
  rw [area_translate]
  by_contra u
  obtain ⟨f,l,t,r,s,z⟩ := leader_failure h _ _ _ _ u
  exact z (kill f l t r s)

#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.crown_leader
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.leader_failure
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.double_of_leader
end EdgeOrder
end Graph
end
end TasakaFour.EvenRows
