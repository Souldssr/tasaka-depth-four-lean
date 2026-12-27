import FourCrownCriterion

/-! Polynomial division on a plane. A single witness suffices to cancel
all earlier factors, including at their intersections with this plane. -/
namespace TasakaFour.EvenRows.Graph.EdgeOrder
noncomputable section
open Finset BrownThree
variable {f g : Tri}

structure DivBy (f P : Tri) : Prop where
  poly : Poly3 P
  quot : ∃ q : Tri, Poly3 q ∧ ∀ t x y, f t x y = P t x y * q t x y

namespace DivBy
variable {P : Tri}

theorem swap (h : DivBy f P) :
    DivBy (fun t x y => f x t y) (fun t x y => P x t y) := by
  obtain ⟨q,p,e⟩ := h.quot
  exact ⟨fun _ _ _ a b c => h.poly _ _ _ b a c,
    fun t x y => q x t y,fun _ _ _ a b c => p _ _ _ b a c,fun t x y => e x t y⟩

theorem start (p : Poly3 f) (z : ∀ t x, f t x 0 = 0) :
    DivBy f (fun _ _ y => y) := by
  obtain ⟨q,pq,e⟩ := split_axis (f:=fun y t x => f t x y)
    (fun _ _ _ a b c => p _ _ _ b c a) z
  exact ⟨fun _ _ _ _ _ c => c,fun t x y => q y t x,
    fun _ _ _ a b c => pq _ _ _ c a b,fun t x y => e y t x⟩

theorem addT (h : DivBy f P) (a b u v : ℂ)
    (z : ∀ x y, f (a*x+b*y) x y = 0) (w : P (a*u+b*v) u v ≠ 0) :
    DivBy f (fun t x y => P t x y * (t-(a*x+b*y))) := by
  obtain ⟨q,pq,e⟩ := h.quot
  have pl {x y : Four} (hx : Poly x) (hy : Poly y) :
      Poly (fun i => a*x i+b*y i) := ((Poly.cn a).mul hx).add ((Poly.cn b).mul hy)
  have eq (x y : ℂ) : q (a*x+b*y) x y = 0 :=
    Poly.cancel (h.poly _ _ _ (pl (.var 0) (.var 1)) (.var 0) (.var 1))
      (pq _ _ _ (pl (.var 0) (.var 1)) (.var 0) (.var 1)) ![u,v,0,0] w
      (fun i => (e _ _ _).symm.trans (z (i 0) (i 1))) ![x,y,0,0]
  obtain ⟨r,pr,s⟩ := split_axis (f:=fun t x y => q (t+(a*x+b*y)) x y)
    (fun _ _ _ ht hx hy => pq _ _ _ (ht.add (pl hx hy)) hx hy)
    (fun x y => by rw [zero_add,eq])
  refine ⟨fun _ _ _ ht hx hy => (h.poly _ _ _ ht hx hy).mul (ht.sub (pl hx hy)),
    fun t x y => r (t-(a*x+b*y)) x y,
    fun _ _ _ ht hx hy => pr _ _ _ (ht.sub (pl hx hy)) hx hy,?_⟩
  intro t x y
  have d := s (t-(a*x+b*y)) x y
  rw [sub_add_cancel] at d
  rw [e,d,mul_assoc]

theorem addX (h : DivBy f P) (b : ℂ)
    (z : ∀ t y, f t (b*y) y = 0) (w : P 0 b 1 ≠ 0) :
    DivBy f (fun t x y => P t x y * (x-b*y)) := by
  have q := (h.swap.addT 0 b 0 1 (fun t y => by rw [zero_mul,zero_add,z])
    (by simpa only [zero_mul,zero_add,mul_one] using w)).swap
  simpa only [zero_mul,zero_add] using q

end DivBy
#print axioms TasakaFour.EvenRows.Graph.EdgeOrder.DivBy.addT

end
end TasakaFour.EvenRows.Graph.EdgeOrder
